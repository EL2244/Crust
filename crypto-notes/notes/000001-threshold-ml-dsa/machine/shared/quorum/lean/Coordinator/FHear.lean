import Coordinator.FLook
import Coordinator.CRest
/-! A true value is shown, and a false one can be accused. -/
namespace Threshold.Moulin.Out.F
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical Lang
open Skel (Prog)
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {o : Ops} {c : Docket × Octets}
  {w : World Store} {k : Key} {Ω : Pt → Big} {E : Env} {pad : Orc.Pad} {σ : Shadow} {t : RWorld K} {b : BK} {gs : List (Option SP)}
  {fs : List (Id × File)} {u : Lim}
variable {X : Option SP → Store → Prop} {nm : Y} {x : File} {st : Claim} {y tk : Bytes}

noncomputable def fpOf (o : Ops) (key : Bytes) (nm : Y) (i j : Place) : Bytes := (Spec.runHash o key nm i j).take 64
theorem fp_octs (key : Bytes) (i j : Place) : Octs 64 (fpOf o key nm i j) := Hon.octs_take _ _
open Hon C in
theorem fh_bytes (k : ClaimOk st) : IsBytes (encClaim st) := by
  obtain ⟨nm, i, j, fp, ty, tau⟩ := st
  have key : IsBytes (encTy ty) ∧ IsBytes tau := by
    cases ty with
    | view y w => exact ⟨ib_cons (by decide) (ib_app (ib_bytesOf _) (ib_cons (by rcases w with _ | _ | _ <;> decide) ib_nil)), k.2.2⟩
    | run r => exact ⟨ib_cons (by decide) (ib_bytesOf _), k.2.2⟩
    | term r p h v => exact ⟨ib_cons (by decide) (ib_app (ib_app (ib_bytesOf _) (ib_cons k.2.2.1 (ib_cons k.2.2.2 ib_nil))) (ib_encP _)), k.2.1.2⟩
    | echo th n v =>
      refine ⟨ib_cons (by decide) (ib_app (ib_app (ib_bytesOf _) ?_) (ib_encV _)), k.2.1.2⟩
      cases n with
      | gv cs =>
        refine ib_cons (by decide) (ib_cons k.2.2.1.1 (ib_flat fun a _ z hz => ?_))
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 hz
        omega
      | _ => exact ib_cons (by decide) ib_nil
  exact ib_cons (by decide) (ib_app (ib_app (ib_app (ib_app (ib_bytesOf _) (ib_cons i.isLt (ib_cons j.isLt ib_nil))) k.1.2) key.1) key.2)
theorem fh_ans {d : Num} {l : Nat} (f : fileAt fs (d, l) (bytesOf nm) = some x) (r : Bytes) :
    ansAt o W fs (d, l) (bytesOf nm ++ r) = outOf (hear o (W d) (d, Fin.ofNat 128 l) x (bytesOf nm ++ r)) := by
  have e : fileAt fs (d, l) (bytesOf nm ++ r) = fileAt fs (d, l) (bytesOf nm) := by
    unfold fileAt
    rw [List.take_left' (length_bytesOf _), List.take_of_length_le (Nat.le_of_eq (length_bytesOf _))]
  rw [ansAt, e, f]; rfl
open Hon C in
theorem fh_row {m : Com} {d l v : Nat} (hN : m.N ≤ 128) (hl : l < m.N) (hv : v < m.N) (ne : v ≠ l) (en : x.name = nm) :
    cut (outOf (hear o m (d, Fin.ofNat 128 l) x (bytesOf nm ++ [l, 0]))) (64 * ix l v) 64 = fpOf o (x.pk (pl v)) nm (pl l) (pl v) := by
  obtain ⟨r1, r2, r3⟩ := read_at (nm := nm) (l := l) 0 []
  rw [hear_at (by omega) 0 [] (y := some .row) (by simp only [hearRead, r1, r2, r3, ne_eq, not_true, if_false, if_true]), Option.elim, lh_row, en,
    List.append_assoc]
  obtain ⟨a, e⟩ := List.getElem?_eq_some_iff.1 ((fel_facts (d := d) hN hl).2 v hv ne)
  have := fun r => lh_cut (F := fun u => (Spec.runHash o (x.pk u) nm (pl l) u).take 64) (fun _ => (octs_take _ _).1) [] r a
  simp only [List.nil_append, List.length_nil, Nat.zero_add, e] at this
  exact this _
variable (hR : Refines code room Rep) (hE : envLaw.Supp E) (hp : Orc.goodPads.Supp pad) (h : Rel (setup W hW) E W Ω X w σ t b gs fs u)
  (hn : c.2.nat = bytesOf nm)
include hR hE hp h hn in
open Hon C in
theorem fh_plaint {i j : Nat} {l v : Place} (f : fileAt fs (c.1.d, l.val) (bytesOf nm) = some x) (hl : l.val < (W c.1.d).N) (hv : v.val < (W c.1.d).N)
    (ne : v ≠ l) (e : i + j - l.val = v.val) :
    Gives (oracleOf Ω E pad) (plaint code W c w i j l.val y) (5 :: bytesOf nm ++ [i, j] ++ fpOf (opsOf Ω E) (x.pk v) nm l v ++ y) := by
  have g := (hearAt_gives hR hE hp h (c.1.d, l.val) (a := bytesOf nm ++ [l.val, 0])
    (ib_app (ib_bytesOf _) (ib_cons l.isLt (ib_cons (by decide) ib_nil)))).1.map
    fun a => 5 :: bytesOf nm ++ [i, j] ++ cut a.1 (64 * ix l.val v.val) 64 ++ y
  rw [fh_ans f, fh_row (hW _).2.2.2.1 hl hv (fun z => ne (Fin.ext z)) (cr_loads h f).1, pl_self, pl_self] at g
  unfold plaint
  rw [hn, e]
  exact g
variable (ok : ClaimOk st ∧ Small st.ty ∧ st.Form) (en : st.name = nm) (lt : st.i.val < (W c.1.d).N ∧ st.j.val < (W c.1.d).N ∧ st.j ≠ st.i)
include hR hE hp h hn ok en lt
open Hon C in
theorem sender_true (f : fileAt fs (c.1.d, st.j.val) (bytesOf nm) = some x) (fp : st.fp = fpOf (opsOf Ω E) (x.pk st.i) nm st.i st.j)
    (e : 5 :: bytesOf nm ++ [st.i.val, st.j.val] ++ st.fp ++ y = encClaim st) (a : Agrees (opsOf Ω E) (x.pk st.i) st) :
    Gives (oracleOf Ω E pad) (atSender code W c w st.i.val st.j.val y) true := by
  have N : (W c.1.d).N ≤ 128 := (hW _).2.2.2.1
  have T := tied Ω hE hp
  have g := fh_plaint (y := y) hR hE hp h hn f lt.2.1 lt.1 lt.2.2.symm (Nat.add_sub_cancel ..)
  rw [fpOf, lh_run, ← fpOf, ← fp, e] at g
  refine g.bind ?_
  obtain ⟨-, r1, r2, r3⟩ := rd_enc ok.1 ok.2.1 []
  rw [List.append_nil] at r1 r2 r3
  obtain ⟨hon, fo, -⟩ := fileAt_ok h f
  have n1 : (⟨st.i.val, by omega⟩ : Fin 128) ≠ (party (c.1.d, st.j.val)).2 := fun z =>
    lt.2.2 (Fin.ext ((congrArg Fin.val z).trans (st_party_val hW hon.1)).symm)
  have n2 : st.i.val < (comAt W (party (c.1.d, st.j.val)).1).N := (comAt_val W c.1.d).symm ▸ lt.1
  have ek : keyTo (fileSec W (party (c.1.d, st.j.val)) x) st.i.val = x.pk st.i := keyTo_file fo (l := ⟨st.i.val, by omega⟩) n2 n1
  have ko : Octs 64 (x.pk st.i) := fo.pk ⟨st.i.val, by omega⟩ n2 n1
  have yb : ∀ z : Y, Terms.yAt (bytesOf z) 0 = z := fun z => by have := Hon.yAt_bytes z []; rwa [List.append_nil] at this
  replace r3 : Terms.cut (encClaim st) 1 64 = bytesOf st.name := r3
  unfold shows
  simp only [List.getD_eq_getElem?_getD, r1, r2, r3, en, Option.getD_some, input_eq h, f, Option.map_some, ek, yb]
  refine (Lang.hash_gives ..).bind ?_
  rw [show [71, 0, 0] ++ encClaim st = input (.pub (.claim st)) 0 from rfl, JPf.Tied.y T (c := .pub (.claim st)) ok.1 rfl, yb]
  refine (Lang.hash_gives ..).bind ?_
  rw [JPf.Tied.y T (c := .pub (.ctx ..)) c.1.d.isLt rfl, yb]
  refine (Lang.hash_gives ..).bind ?_
  rw [JPf.Tied.take T (c := .key _ (noteCall ..)) ⟨ko, trivial, by simp, by simp⟩ rfl (by decide)]
  generalize hz : Big.take _ 32 = z
  have zo : Octs 32 z := hz ▸ octs_take _ _
  have k := (hearAt_gives hR hE hp h (c.1.d, st.j.val) (a := bytesOf nm ++ st.j.val :: 3 :: (encClaim st ++ (List.range (W c.1.d).N).flatMap fun _ => z))
    (ib_app (ib_bytesOf _) (ib_cons st.j.isLt (ib_cons (by decide) (ib_app (fh_bytes ok.1) (ib_flat fun _ _ => zo.2)))))).1
  rw [fh_ans f, (says_show N lt.1 (cr_loads h f).1 ok.1 ok.2.1 (fun _ => zo.1) rfl lt.2.1 rfl).2 en ok.2.2 lt.2.2 (fp.trans (en ▸ rfl)) a [st.i.val]
    (by simp) (.inl List.mem_cons_self) fun l hl => by
      rw [List.mem_singleton.1 hl, pl_self]
      exact ⟨lt.1, fun v => lt.2.2 (Fin.ext v.symm), hz.symm⟩] at k
  rw [List.append_assoc, List.append_assoc]
  exact k.bind (decide_eq_true (p := x.pk st.i ≠ []) (fun v => by have := ko.1; rw [v] at this; cases this) ▸ rfl)
open Hon C in
theorem owner_can (f : fileAt fs (c.1.d, st.i.val) (bytesOf nm) = some x) (fp : st.fp = fpOf (opsOf Ω E) (x.pk st.j) nm st.i st.j)
    (e : 5 :: bytesOf nm ++ [st.i.val, st.j.val] ++ st.fp ++ y = encClaim st ++ tk)
    (l : IsBytes tk ∧ tk.length = if (encClaim st ++ tk)[131]? = some 3 then 32 else 0) (q : Ticketed (opsOf Ω E) (x.pk st.j) st tk)
    (a : ¬ Agrees (opsOf Ω E) (x.pk st.j) st) : ∃ z, Gives (oracleOf Ω E pad) (atOwner code W c w st.i.val st.j.val y) z ∧ z.1 ≠ [] := by
  have N : (W c.1.d).N ≤ 128 := (hW _).2.2.2.1
  have ne : st.j.val ≠ st.i.val := fun v => lt.2.2 (Fin.ext v)
  have g := fh_plaint (y := y) hR hE hp h hn f lt.1 lt.2.1 lt.2.2 (Nat.add_sub_cancel_left ..)
  rw [← fp, e] at g
  have k := (hearAt_gives hR hE hp h (c.1.d, st.i.val) (a := bytesOf nm ++ st.i.val :: 1 :: (encClaim st ++ tk))
    (ib_app (ib_bytesOf _) (ib_cons st.i.isLt (ib_cons (by decide) (ib_app (fh_bytes ok.1) l.1))))).1
  refine ⟨_, g.bind (by rw [hn, List.append_assoc]; exact k), fun v => ?_⟩
  obtain ⟨r1, r2, r3⟩ := read_at (nm := nm) (l := st.i.val) 1 (encClaim st ++ tk)
  have z : (encClaim st ++ tk).length - (if (encClaim st ++ tk).getD 131 0 = 3 then 32 else 0) = (encClaim st).length := by
    rw [List.getD_eq_getElem?_getD, List.length_append, l.2]
    cases (encClaim st ++ tk)[131]? <;> simp
  dsimp only at v
  rw [fh_ans f, hear_at (by omega) 1 _ (y := some (.accuse st tk)) (by
    simp only [hearRead, r1, r2, r3, ne_eq, not_true, if_false, z, List.take_left', List.drop_left', claim_read ok.1 ok.2.1, Option.map_some]),
    Option.elim] at v
  have m := mem_fel (d := c.1.d) N lt.1 lt.2.1 ne
  rw [pl_self st.j] at m
  simp only [disputeCall] at v
  rw [if_pos ⟨⟨en.trans (cr_loads h f).1.symm, (pl_self _).symm, m, ok.2.2⟩, q, a, fp.trans (en ▸ rfl)⟩, lh_out] at v
  have := congrArg List.length v
  rw [lh_len fun _ => note_len .., (fel_facts N lt.1).1, List.length_nil] at this
  omega
end Threshold.Moulin.Out.F
