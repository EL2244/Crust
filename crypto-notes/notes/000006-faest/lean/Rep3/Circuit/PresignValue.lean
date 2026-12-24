import Rep3.Spec.PresignListing
import Rep3.Circuit.Vole
/-! `preSign` with a fixed hash, in terms of the secrets of the listing and the hashes that it computes in the clear. -/
namespace Faest.Rep3.Presign
open Presigner
variable {C : Ctx} {α β : Type}

theorem hash_bind {m} (H : Query → BitVec m) (p : Prog (RO m) α) (f : α → Prog (RO m) β) :
    withHash H (p.bind f) = withHash H (f (withHash H p)) := by
  induction p <;> simp [Prog.bind, withHash, *]
theorem hash_bind' {m} (H : Query → BitVec m) (p : Prog (RO m) α) (f : α → Prog (RO m) β) :
    withHash H (p >>= f) = withHash H (f (withHash H p)) := hash_bind ..
theorem hash_pure {m} (H : Query → BitVec m) (a : α) : withHash H (pure a) = a := rfl
theorem hash_mapList {m} (H : Query → BitVec m) (f : α → Prog (RO m) β) (l) :
    withHash H (Prog.mapList f l) = l.map fun a => withHash H (f a) := by
  induction l <;> simp [Prog.mapList, hash_bind, withHash, *]

theorem pieces_flatten (l : List Bits) (r) : pieces (l.map (·.length)) (l.flatten ++ r) = l := by
  induction l <;> simp [pieces, *]

variable (P : Presigner C)

def hashes (iv : BitVec 128) (Y : C.Cols) (offset : C.Key) : List (BitVec 10) :=
  tab C.P.nmult fun e => withHash P.H (C.h5 iv e ((C.labels Y).getD e 0 ^^^ offset))

def secrets (k r : C.Key) (iv : BitVec 128) : Secrets C :=
  let keys := C.expandTree iv (fun _ => false) (C.noKeys.setIfInBounds 0 r)
  let lv := C.leaves (withHash P.H (C.uhash iv)) iv keys
  let pre := C.signerPre (C.streams iv lv) (C.prg r iv (2 ^ 31 - 1) _)
  { commitment := bitsL (lv.map (·.map (·.2))).flatten ++ bitsL pre.c.toList ++
      bitsL (C.cmultOf pre.ubar (hashes P iv pre.Y 0) (hashes P iv pre.Y (pre.u.setWidth _))).toList ++ toBits (C.ext P.pk.x k ^^^ pre.u)
    u := C.bitsToField pre.u, V := C.liftRows pre.Y, ubar := pre.ubar, vbar := C.maskShares pre.Y (C.gateRow (hashes P iv pre.Y 0))
    z := fun c => (C.cons (signerAlg _) P.pk (Vector.ofFn fun i => [(C.liftRows pre.Y)[i], .ofBool ((C.ext P.pk.x k).getLsbD i)])).map (·.getD c 0)
    nodes := Vector.ofFn fun α => ⟨keys.getD (α + 1) 0⟩ }

structure Matches (ivpre : Bits) (S : Secrets C) (p : C.Presig) : Prop where
  commitment : S.commitment = commitmentBits p.pub
  length : S.commitment.length = (comSizes C).sum + cSize C + C.P.ell
  hashes : S.voleHashes (P.ch1 ivpre S.commitment) = voleHashBits p.pub
  a : S.a (P.ch2 ivpre S.commitment (S.voleHashes (P.ch1 ivpre S.commitment))) = p.a
  nodes : S.nodes = (trio C).nodesOf p

theorem parse {coms : List (List C.Com)} (h : (coms.map bitsL).map (·.length) = comSizes C) (ivpre : BitVec 128)
    (c : Vector (BitVec C.P.ell) (C.P.tau - 1)) (cm : Vector (BitVec C.P.nmult) 10) (d : BitVec C.P.ell) :
    let v := bitsL coms.flatten ++ bitsL c.toList ++ bitsL cm.toList ++ toBits d
    v.length = (comSizes C).sum + cSize C + C.P.ell ∧
    P.ch1 (toBits ivpre) v = withHash P.H (C.hash .H21 (C.z1 (withHash P.H (C.label P.pk)) (withHash P.H (C.hashComs coms)) c cm ivpre) _) ∧
    ∀ ut vt : Vector C.K 4, P.ch2 (toBits ivpre) v (bitsK ut.toList ++ bitsK vt.toList) =
      withHash P.H (C.hash .H22 (C.z2 (P.ch1 (toBits ivpre) v) ut vt d) _) := by
  intro v
  have f : bitsL coms.flatten = (coms.map bitsL).flatten := by clear h v; induction coms <;> simp_all [bitsL]
  have e : v = (coms.map bitsL).flatten ++ ((bitsL c.toList ++ bitsL cm.toList) ++ toBits d) := by simp only [v, f, List.append_assoc]
  have l1 : (coms.map bitsL).flatten.length = (comSizes C).sum := by rw [List.length_flatten, h]
  have l2 : (bitsL c.toList ++ bitsL cm.toList).length = cSize C := by simp [bitsL_length, cSize]
  have dr : v.drop (comSizes C).sum = _ := e ▸ List.drop_left' l1
  have pc : pieces (comSizes C) v = coms.map bitsL := by rw [e, ← h, pieces_flatten]
  refine ⟨by rw [e, List.length_append, List.length_append, l1, l2, toBits_length]; omega, ?_, fun _ _ => ?_⟩
  · simp only [ch1, pc, dr, List.take_left' l2]
    simp only [Presigner.hash, label, Ctx.z1, Ctx.hashComs, hash_bind, hash_mapList, List.map_map, Function.comp_def, List.append_assoc]
  · simp only [ch2, dr, List.drop_left' l2]
    simp only [Presigner.hash, Ctx.z2, List.append_assoc]

theorem secrets_match (k r : C.Key) (ivpre : BitVec 128) :
    Matches P (toBits ivpre) (secrets P k r (P.iv (toBits ivpre))) (withHash P.H (C.preSign k P.pk r ivpre)) := by
  have h1 (iv Y o) : ((C.labels Y).zipIdx.map fun x => withHash P.H (C.h5 iv x.2 (x.1 ^^^ o))) = hashes P iv Y o :=
    List.ext_getElem (by simp [hashes, tab, Ctx.labels]) fun i hi _ => by
      have hi : i < (C.labels Y).length := by simpa using hi
      simp [hashes, tab, hi]
  have h0 (iv Y) : ((C.labels Y).zipIdx.map fun x => withHash P.H (C.h5 iv x.2 x.1)) = hashes P iv Y 0 := by simpa using h1 iv Y 0
  have hiv : withHash P.H (C.hash .H4 (C.zH4 ivpre (withHash P.H (C.label P.pk))) 128) = P.iv (toBits ivpre) := rfl
  simp only [Ctx.preSign, hash_bind', hash_pure, hash_mapList, List.map_map, Function.comp_def, h1, h0, hiv, secrets]
  generalize P.iv (toBits ivpre) = iv
  generalize C.expandTree iv _ _ = keys
  have sizes : (((C.leaves (withHash P.H (C.uhash iv)) iv keys).map (·.map (·.2))).map bitsL).map (·.length) = comSizes C := by
    simp [Ctx.leaves, comSizes, tab, bitsL_length]
  generalize C.leaves _ iv keys = lv at sizes
  generalize C.signerPre _ _ = pre
  generalize C.cmultOf _ _ _ = cm
  obtain ⟨a, b, c⟩ := parse P sizes ivpre pre.c cm (C.ext P.pk.x k ^^^ pre.u)
  refine ⟨rfl, a, ?_, ?_, rfl⟩
  · simp only [Secrets.voleHashes, b, voleHashBits]
  · simp only [Secrets.voleHashes, c, b, Secrets.a, Ctx.owfProve]

end Faest.Rep3.Presign
