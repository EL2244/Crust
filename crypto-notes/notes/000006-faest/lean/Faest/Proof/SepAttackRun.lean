import Faest.Proof.SepDefs
/-! The attack against the real oracles, as a program over the random oracle. -/
namespace Faest.Sep.Att
open Prog hiding pure bind
open Ctx
variable {C : Ctx} {a : Nat} {S X : Sig} {α β : Type}

theorem answer_bind (p : Prog (S.plus X) α) (f : α → Prog (S.plus X) β) (x) :
    (p.bind f).answer x = (p.answer x).bind fun a => (f a).answer x := lift_bind _ _ _
theorem answer_pure (a : α) (x) : (Prog.pure a : Prog (S.plus X) α).answer x = .pure a := rfl
theorem answer_mapList (f : α → Prog (S.plus X) β) (l x) :
    (mapList f l).answer x = mapList (fun a => (f a).answer x) l := lift_mapList _ _ _
theorem answer_brk (q x) : (C.askBrk a (S := S) q).answer x = .pure (x q) := rfl

theorem answer_trapdoor (s known) : (C.trapdoor a (S := S)).answer (C.brk a s known) = .pure s := by
  simp only [trapdoor, bind_eq, pure_eq, answer_bind, answer_mapList, answer_brk, mapList_pure, pure_bind', answer_pure]
  congr 1
  have h : s.toNat < ((allBits (C.P.lam - a)).map fun s' => C.brk a s known ⟨s', 0, 0, 0, 0⟩).length := by
    simpa [allBits] using s.isLt
  rw [(List.findIdx_eq h).2 ⟨by simp [allBits, brk], fun j hj => ?_⟩]
  · simp
  · have : BitVec.ofNat (C.P.lam - a) j ≠ s := fun e => by
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hj s.isLt)] at this
      omega
    simp [allBits, brk, this]

abbrev Found (C : Ctx) := Signature C.P × Block × BitVec (3 * C.P.lam) × Nat × C.Key

def found (x : (C.BrkSig a).Fn) (s : BitVec (C.P.lam - a)) (σ : Signature C.P) (iv : Block) (uh : BitVec (3 * C.P.lam)) : List (Found C) :=
  ((List.range C.P.tau).map fun i => x ⟨s, uh, iv, i, σ.coms.getD i 0⟩).zipIdx.filterMap fun (r, i) =>
    r.join.map fun r => (σ, iv, uh, i, r)

def probe (x : (C.BrkSig a).Fn) (s : BitVec (C.P.lam - a)) (pk : PK C.P) (bj : Option Bits × Nat) : Prog C.O (List (Found C)) :=
  let σ := Signature.read C.P (bj.1.getD [])
  (C.hash .H20 (C.z0 pk (message bj.2)) (2 * C.P.lam)).bind fun mu => (C.hash .H4 (C.zH4 σ.ivpre mu) 128).bind fun iv =>
    (C.uhash iv).bind fun uh => .pure (found x s σ iv uh)

def keyOf (hits : List (List (Found C))) : C.Key :=
  (hits.flatten.head?.map fun (σ, iv, uh, i, r) => C.keyOfLeaf σ iv uh i r).getD 0

def messages (qs : Nat) : List Bits := (List.range qs).map message

def forge (k : C.Key) (pk : PK C.P) (qs : Nat) : Prog C.O Bool :=
  (C.sign k pk (message qs) 0).bind fun σ => C.verifyBits pk (message qs) ((σ.map Signature.toBits).getD [])

def tail (x : (C.BrkSig a).Fn) (s : BitVec (C.P.lam - a)) (pk : PK C.P) (fin : C.Key → Prog C.O Bool)
    (bs : List (Option Bits)) : Prog C.O Bool :=
  (mapList (probe x s pk) bs.zipIdx).bind fun hits => fin (keyOf hits)

theorem sim_ro (det k pk x) (p : Prog C.O α) (st) :
    ((C.askRO a p).answer x).simulate (C.wireOracles det k pk) st =
      p.bind fun o => .pure (o, st) := by
  induction p with
  | pure a => rfl
  | unif n g ih => exact congrArg (Prog.unif n) (funext ih)
  | query q g ih => exact congrArg (Prog.query (S := C.O) q) (funext ih)

theorem sim_mapList {σ : Type} {T : Sig} {h : Handler S T σ} {f : α → Prog S β} {g : α → Prog T β} {st}
    (e : ∀ a, (f a).simulate h st = (g a).bind fun o => .pure (o, st)) (l) :
    (mapList f l).simulate h st = (mapList g l).bind fun o => .pure (o, st) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [mapList, simulate_bind, e, ih, bind_assoc', pure_bind', simulate_pure]

theorem sim_signs (det k pk) (x : X.Fn) (l : List Nat) (st) :
    (mapList (fun j => (ask (S := C.WSig.plus X) (.inl (.sign (message j)))).answer x) l).simulate (C.wireOracles det k pk) st =
      (mapList (C.signBits det k pk) (l.map message)).bind fun bs => .pure (bs, ((l.map message).zip bs).reverse ++ st) := by
  induction l generalizing st with
  | nil => rfl
  | cons j l ih =>
    have e : ((ask (S := C.WSig.plus X) (.inl (.sign (message j)))).answer x).simulate (C.wireOracles det k pk) st =
        (C.signBits det k pk (message j)).bind fun σ => .pure (σ, (message j, σ) :: st) :=
      simulate_ask (S := C.WSig) (C.wireOracles det k pk) (.sign (message j)) st
    simp only [mapList, List.map_cons, simulate_bind, e, bind_assoc', pure_bind', ih,
      simulate_pure, List.zip_cons_cons, List.reverse_cons, List.append_assoc, List.singleton_append]

theorem message_inj {i j : Nat} (hi : i < 2 ^ 128) (hj : j < 2 ^ 128) (h : message i = message j) : i = j := by
  have := congrArg BitVec.toNat (toBits_injective h)
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

theorem messages_nodup {qs : Nat} (h : qs ≤ 2 ^ 64) : (messages qs).Nodup := by
  rw [messages, List.Nodup, List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun ha hb hne e => hne (message_inj (by have := List.mem_range.1 ha; omega)
    (by have := List.mem_range.1 hb; omega) e)) List.nodup_range

theorem fresh {qs : Nat} (h : qs ≤ 2 ^ 64) (bs : List (Option Bits)) :
    ((((messages qs).zip bs).reverse ++ []).map fun e : Bits × Option Bits => e.1).contains (message qs) = false := by
  refine Bool.eq_false_iff.2 fun hc => ?_
  obtain ⟨e, he, h1⟩ := List.mem_map.1 (List.contains_iff_mem.1 hc)
  rw [List.append_nil, List.mem_reverse] at he
  obtain ⟨j, hj, h2⟩ := List.mem_map.1 (List.of_mem_zip he).1
  have := List.mem_range.1 hj
  have := message_inj (i := j) (j := qs) (by omega) (by omega) (h2.trans h1)
  omega

theorem sim_recover (det k pk s known qs) :
    ((C.recover a qs pk).answer (C.brk a s known)).simulate (C.wireOracles det k pk) [] =
      (mapList (C.signBits det k pk) (messages qs)).bind fun bs =>
        (mapList (probe (C.brk a s known) s pk) bs.zipIdx).bind fun hits =>
          .pure (keyOf hits, ((messages qs).zip bs).reverse ++ []) := by
  simp only [recover, bind_eq, pure_eq, answer_bind, answer_trapdoor, pure_bind', answer_mapList, simulate_bind,
    answer_pure, simulate_pure]
  rw [sim_signs, bind_assoc']
  refine congrArg (Prog.bind _) (funext fun bs => ?_)
  rw [pure_bind', sim_mapList (g := probe (C.brk a s known) s pk) fun ⟨b, j⟩ => by
    simp only [probe, found, simulate_bind, sim_ro, bind_assoc', pure_bind', answer_brk, mapList_pure, simulate_pure]]
  simp only [keyOf, messages, bind_assoc', pure_bind']

theorem game_eq (det s known) {qs : Nat} (h : qs ≤ 2 ^ 64) :
    C.advEUFWire det (fun pk => (C.attack a qs pk).answer (C.brk a s known)) =
      probROM (C.keyGen.bind fun kp => (mapList (C.signBits det kp.1 kp.2) (messages qs)).bind
        (tail (C.brk a s known) s kp.2 fun k => forge k kp.2 qs)) := by
  unfold advEUFWire
  congr 1
  refine congrArg (Prog.bind _) (funext fun ⟨k, pk⟩ => ?_)
  simp only [attack, bind_eq, pure_eq, answer_bind, simulate_bind, sim_recover, bind_assoc', pure_bind', sim_ro,
    answer_pure, simulate_pure, fresh h, forge, Bool.not_false, Bool.and_true, bind_pure']
  rfl

end Faest.Sep.Att
