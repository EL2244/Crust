import Gyre.Records.Proof.FollowTools
import Gyre.Records.Proof.FollowPick
/-! # Code whose result is fixed by the tables: checks of signatures, parcels and what a newcomer reads -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice pick node pointsOf tape)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {g : Whole p π} {z : Seeds p.N π} {keys : ℕ → Party p → Key} {ω : Coins p} {gf : ℕ → Party p → Vec 5 Fq}
  {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {s s' u : Shadow p π} {t t₁ : Reshare.State p} {α : Type}
/-- From the state `s` the code can only end with a result in `P`, in the same state. -/
def Still (ρ : Reader z (Shadow p π)) (s : Shadow p π) (c : Code p π α) (P : α → Prop) : Prop := ∀ b u, ρ.Runs c s b u → P b ∧ u = s
section
variable {ρ : Reader z (Shadow p π)} {β : Type}
theorem Still.pure {P : α → Prop} {a : α} (h : P a) : Still ρ s (pure a) P := fun _ _ r => ⟨r.pure.1 ▸ h, r.pure.2⟩
theorem Still.bind {c : Code p π α} {f : α → Code p π β} {P Q} (h : Still ρ s c P) (hf : ∀ a, P a → Still ρ s (f a) Q) : Still ρ s (c >>= f) Q :=
  fun _ _ r => by obtain ⟨x, v, r1, r2⟩ := r.bind; obtain ⟨a, rfl⟩ := h _ _ r1; exact hf _ a _ _ r2
theorem Still.foldlM {Z : Type} {V : Z → Type} {e : (z : Z) → V z} {f : List α → β → Code p π (List α)} {f' : ℕ → α → β → Prog Z V α} {n : ℕ} (l : List β)
    (h : ∀ a : List α, a.length = n → ∀ b ∈ l, Still ρ s (f a b) (· = a.mapIdx fun c y => ev e (f' c y b))) (a : List α) (ha : a.length = n) :
    Still ρ s (l.foldlM f a) (· = a.mapIdx fun c y => ev e (l.foldlM (f' c) y)) := by
  induction l generalizing a with
  | nil => exact .pure (List.ext_getElem (by simp) fun _ _ _ => by simp)
  | cons b l ih =>
    rw [List.foldlM_cons]
    refine (h a ha b (.head _)).bind ?_
    rintro _ rfl
    simpa only [List.mapIdx_mapIdx, List.foldlM_cons, ev_bind, Function.comp_def] using
      ih (fun a ha b hb => h a ha b (.tail _ hb)) (a.mapIdx fun c y => ev e (f' c y b)) (by simpa using ha)
theorem Still.mapM {f : β → Code p π α} {φ : β → α} (l : List β) (h : ∀ b ∈ l, Still ρ s (f b) (· = φ b)) : Still ρ s (l.mapM f) (· = l.map φ) := by
  induction l with
  | nil => simp only [List.mapM_nil]; exact .pure rfl
  | cons b l ih =>
    simp only [List.mapM_cons]
    exact (h b (.head _)).bind fun _ e => (ih fun b hb => h b (.tail _ hb)).bind fun _ e' => .pure (by rw [e, e']; rfl)
theorem Still.imp {c : Code p π α} {P Q} (h : Still ρ s c P) (i : ∀ a, P a → Q a) : Still ρ s c Q := fun _ _ r => ⟨i _ (h _ _ r).1, (h _ _ r).2⟩
theorem Still.map {c : Code p π α} {f : α → β} {P} (h : Still ρ s c fun a => P (f a)) : Still ρ s (f <$> c) P :=
  fun _ _ r => by obtain ⟨a, r', rfl⟩ := r.map; exact h _ _ r'
theorem Still.each {n : ℕ} {f : Fin n → Code p π α} {v : Fin n → α} (h : ∀ i, Still ρ s (f i) (· = v i)) : Still ρ s (each n f) (· = v) := by
  induction n with
  | zero => exact .pure (funext fun i => i.elim0)
  | succ n ih =>
    rw [each_succ]
    exact (h 0).bind fun a e => (ih (v := fun i => v i.succ) fun i => h i.succ).bind fun w e' =>
      .pure (funext fun i => by subst e e'; exact Fin.cases rfl (fun _ => rfl) i)
theorem Still.runs {c : Code p π α} {a} (h : Still ρ s c (· = a)) : ρ.Runs c s a s := by
  obtain ⟨⟨b, v⟩, r⟩ := (lawWith ρ.g c s).support_nonempty
  obtain ⟨rfl, rfl⟩ := h b v r; exact r
theorem Reader.Runs.ret {τ : Type} {ρ : Reader z τ} {a : α} {t : τ} : ρ.Runs (Pure.pure a) t a t := mem_lawWith_pure.2 rfl
theorem Reader.Runs.seq {τ : Type} {ρ : Reader z τ} {c : Code p π α} {f : α → Code p π β} {a b} {t u v : τ} (h : ρ.Runs c t a u)
    (h' : ρ.Runs (f a) u b v) : ρ.Runs (c >>= f) t b v := mem_lawWith_seq.2 ⟨(a, u), h, h'⟩
end
theorem pmf_pure {l : PMF α} {a : α} (h : ∀ y ∈ l.support, y = a) : l = .pure a := by
  ext x; rw [PMF.pure_apply]; split
  · subst x; exact (PMF.apply_eq_one_iff ..).2 (Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨l.support_nonempty, h⟩)
  · exact (PMF.apply_eq_zero_iff ..).2 fun c => ‹¬ _› (h x c)
variable {wd : Batch p π → Script p π → ℕ} {β : Type}
theorem trueRun_seq (c : Code p π α) (f : α → Code p π β) :
    trueRun z wd ω gf (c >>= f) = trueRun z wd ω gf c >>= fun a => trueRun z wd ω gf (f a) := funext fun _ => serve_seq ..
theorem trueRun_map (c : Code p π α) (f : α → β) : trueRun z wd ω gf (f <$> c) = f <$> trueRun z wd ω gf c := funext fun _ => serve_map ..
theorem run_seq (c : Code p π α) (f : α → Code p π β) : run z wd (c >>= f) = run z wd c >>= fun a => run z wd (f a) :=
  funext fun _ => serve_seq ..
theorem lft_still {c : Code p π α} {a} (h : Still (reader g z wd ω gf) s c (· = a)) : lft g (trueRun z wd ω gf c) s = .pure (a, s) := by
  rw [lft_trueRun]; exact pmf_pure fun y hy => Prod.ext (h _ _ hy).1 (h _ _ hy).2
/-- The code reads no stream and no pad. -/
def plain : Service p.N π ⊕ In p π → Prop | .inr (.stream ..) | .inr (.pad ..) => False | _ => True
def Plain (c : Code p π α) : Prop := Path plain (fun _ _ => True) (fun _ => True) c
theorem Plain.run {c : Code p π α} (h : Plain c) : trueRun z wd ω 0 c = run z wd c := by
  funext s
  induction c generalizing s with
  | ret => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b) s)
  | ask x k ih =>
    have e : (fun r : _ × Shadow p π => trueRun z wd ω 0 (k r.1) r.2) = fun r => Records.run z wd (k r.1) r.2 := funext fun r => ih r.1 (h.2 _ trivial) r.2
    rcases x with x | x
    · exact congrArg (Prog.bind _) e
    · have r : trueRead z wd ω 0 x = read z wd True x := by
        cases x <;> first | exact h.1.elim | rfl | skip
        rw [trueRead, show less ((0 : ℕ → Party p → Vec 5 Fq) _ _) = id from funext less_zero, ite_self, id_map]
      exact congrArg₂ Prog.bind (congrFun r s) e
theorem rgt_still {c : Code p π α} {a st} (pl : Plain c) (h : Still (reader g z wd ω 0) s c (· = a)) (L : Listed g s)
    (K : Shows (Disclosed t) s) (sm : Same s.state st) : rgt g ω Γ H E (run z wd c) (s.on st, t) = .pure (a, s.on st, t) := by
  have b := run_on (z := z) (wd := wd) c s st sm
  have h' : Tri g (Disclosed t) (run z wd c) (s.on st) fun _ _ => True := by
    unfold Tri; rw [b]; exact Path.map (tri_run c L K) fun _ _ => trivial
  rw [rgt_quiet h', show lft g (run z wd c) (s.on st) = _ from (congrArg _ b).trans (fixed_map ..), PMF.map_comp,
    show fixed (ansG g) (run z wd c s) = lft g (run z wd c) s from rfl, ← pl.run (ω := ω), lft_still h, PMF.pure_map]; rfl
theorem still_ask {x : In p π} {P} (h : Tri g (fun _ => True) (trueRead z wd ω gf x) s fun a u => P a ∧ u = s) : Still (reader g z wd ω gf) s (ask x) P :=
  fun b u r => by unfold Reader.Runs ask at r; rw [lawWith_call] at r; exact fixed_support h _ r
theorem still_use {x : Service p.N π} {a} (h : service (Q := Ocall p π) (R := Oreply p π) p.C True True z x s.book = pure (a, s.book)) :
    Still (reader g z wd ω gf) s (use x) (· = a) := fun b u r => by
  unfold Reader.Runs use at r; rw [lawWith_call] at r
  simp only [reader, lft, codeHost, h] at r
  cases (PMF.mem_support_pure_iff ..).1 r; exact ⟨rfl, rfl⟩
/-- The verdict of the ideal service on a signature. -/
def verifies (z : Seeds p.N π) (b : Book p.N π) (i : Party p) (m : Bytes) (σ : π.sig.Sig) : Prop :=
  if i ∈ p.C then ∃ k ∈ b.enrolled i, π.checks k m σ else π.checks (z.id i).1 m σ ∧ (True → (i, m) ∈ b.signed)
theorem still_signedBy (i m σ) : Still (reader g z wd ω gf) s (signedBy enc i m σ) (· = σ.elim False (verifies z s.book i (enc m))) := by
  cases σ; exacts [.pure rfl, still_use rfl]
def checked (z : Seeds p.N π) (enc : Text p π → Bytes) (b : Book p.N π) (v : Purpose p π) (R : Record p π) (links : Sigs p π) : Prop :=
  R.com.Ok ∧ 1 ≤ R.com.f ∧ Set.InjOn R.keys R.com.members ∧ ∀ l ∈ R.com.members, (links l).elim False (verifies z b l (enc (.link v (R.keys l))))
theorem still_checkRecord (v R links) : Still (reader g z wd ω gf) s (checkRecord enc v R links) (· = checked z enc s.book v R links) :=
  .map ((Still.each fun _ => still_signedBy _ _ _).imp fun _ e => by subst e; rfl)
/-- The key that the holder of a slot opens. -/
def opened (z : Seeds p.N π) (b : Slot π) (ct : π.kem.CT) : Key := (uniformKey True z b ct).getD (π.opens (z.kem b).2 ct)
theorem still_decaps (b ct) : Still (reader g z wd ω gf) s (use (.decaps b ct)) (· = opened z b ct) :=
  still_use (by simp only [service, serveWith, opened]; cases uniformKey .. <;> rfl)
/-- The stream of a gift, as honest code reads it. -/
def giftRead (g : Whole p π) (z : Seeds p.N π) (gf : ℕ → Party p → Vec 5 Fq) (K : Key) (ct : π.kem.CT) (sid : Batch p π) (V : Script p π)
    (i j : Party p) : Long := (if i ∉ p.C ∧ secret z (sid.1.taker j) ct = some K then less (gf ((sid.2 i).getD 0) j) else id)
  (if True ∧ secret z (sid.1.taker j) ct = some K then gPriv g (.give K ct sid V i j) else gPub g (.give K ct sid V i j))
theorem still_give (K ct sid V i j) : Still (reader g z wd ω gf) s (ask (.give K ct sid V i j)) (· = giftRead g z gf K ct sid V i j) :=
  still_ask (Tri.map ((Tri.readGive True K ct sid V i j).imp fun _ _ m => ⟨by
    rw [m.2]; unfold giftRead; split_ifs <;> rfl, m.1⟩))
theorem giftRead_link {K ct sid V i j} (hi : i ∉ p.C) (h : secret z (Job.taker sid.1 j) ct = some K) (k : Fin (5 * 256)) :
    nth (giftRead g z gf K ct sid V i j) k = nth (gPriv g (.give K ct sid V i j) : Long) k - gf ((sid.2 i).getD 0) j k := by
  rw [giftRead, if_pos ⟨hi, h⟩, if_pos ⟨trivial, h⟩, nth_less]
/-- The table of noted shares does not bear on a stream whose giver is corrupt or whose noted share is zero. -/
theorem giftRead_zero {K ct sid V i j} (h : i ∈ p.C ∨ gf ((Prod.snd sid i).getD 0) j = 0) :
    giftRead g z gf K ct sid V i j = giftRead g z 0 K ct sid V i j := by
  unfold giftRead
  rcases h with h | h
  · simp only [h, not_true, false_and, if_false]
  · rw [h]; rfl
def parcelsOf (g : Whole p π) (z : Seeds p.N π) (gf : ℕ → Party p → Vec 5 Fq) (i : Party p) (sid : Batch p π) (V : Script p π)
    (links : Party p → Option (π.kem.CT × Key)) (share : Party p → Vec 5 Fq) : Parcels p π :=
  fun j => (links j).map fun e => (e.1, fun k => share j k + nth (giftRead g z gf e.2 e.1 sid V i j) k)
/-- The streams that a giver reads, and its signature on the parcels. -/
def wrapUp (i : Party p) (sid : Batch p π) (V : Script p π) (links : Party p → Option (π.kem.CT × Key)) (share : Party p → Vec 5 Fq) :
    Code p π (Parcels p π) := each p.N fun j => (links j).elim (pure none) fun e =>
  (fun (y : Long) => some (e.1, fun k => share j k + nth y k)) <$> ask (.give e.2 e.1 sid V i j)
def sealUp (enc : Text p π → Bytes) (i : Party p) (sid : Batch p π) (V : Script p π) (a : Parcels p π) : Code p π (Sent p π) :=
  (fun (σ : Option π.sig.Sig) => { parcels := a, sigs := fun _ => σ }) <$> use (.sign i (enc (.gift sid V a)))
theorem hand_eq (x : Proc p π) (sid V links share) :
    hand enc x sid V links share = wrapUp x.party sid V links share >>= sealUp enc x.party sid V := rfl
theorem still_wrapUp (i sid V links share) :
    Still (reader g z wd ω gf) s (wrapUp i sid V links share) (· = parcelsOf g z gf i sid V links share) := .each fun j => by
  unfold parcelsOf; cases links j
  · exact .pure rfl
  · exact .map ((still_give _ _ _ _ _ _).imp fun _ e => by rw [e]; rfl)
theorem plain_wrapUp (i) (sid : Batch p π) (V links share) : Plain (wrapUp i sid V links share) := Path.each' fun j => by
  cases links j; exacts [trivial, Path.map (mid := fun _ => True) ⟨trivial, fun _ _ => trivial⟩ fun _ _ => trivial]
/-- What a newcomer reads from each giver. -/
def gotOf (g : Whole p π) (z : Seeds p.N π) (enc : Text p π → Bytes) (gf : ℕ → Party p → Vec 5 Fq) (bk : Book p.N π) (b : Slot π) (j : Party p)
    (sid : Batch p π) (V : Script p π) (gifts : Party p → Option (Parcels p π × π.sig.Sig)) (i : Party p) : Option (List Fq) :=
  (gifts i).bind fun y => if i ∈ sid.1.com.members ∧ verifies z bk i (enc (.gift sid V y.1)) y.2 then
    (y.1 j).map fun w => List.ofFn fun k => w.2 k - nth (giftRead g z gf (opened z b w.1) w.1 sid V i j) k else none
theorem still_gather (b j sid V gifts) :
    Still (reader g z wd ω gf) s (gather enc b j sid V gifts) (· = gotOf g z enc gf s.book b j sid V gifts) := by
  rw [gather_eq]
  refine .each fun i => ?_
  unfold gatherAt gotOf
  rcases gifts i with _ | y
  · exact .pure rfl
  refine (still_signedBy _ _ _).bind fun _ e => ?_
  subst e; rw [Option.bind_some]
  by_cases c : i ∈ sid.1.com.members ∧ verifies z s.book i (enc (.gift sid V y.1)) y.2
  · rw [if_pos c, if_pos (by exact c)]; cases y.1 j
    · exact .pure rfl
    · exact (still_decaps _ _).bind fun _ e => .map ((still_give _ _ _ _ _ _).imp fun _ e' => by rw [e', e]; rfl)
  · rw [if_neg c, if_neg (by exact c)]; exact .pure rfl
/-- The slot of a newcomer that passes its checks. -/
def admitted (z : Seeds p.N π) (enc : Text p π → Bytes) (bk : Book p.N π) (σ : Drawn p π) (j : Party p) (old : Label p π) (R : Record p π)
    (links : Sigs p π) : Option (Slot π) := (σ.slot (· = (j, (some old, R.label, R.com), R.keys j))).filter fun _ =>
  j ∈ R.com.members ∧ old.record.com.Ok ∧ old.record.com.Fit ∧ checked z enc bk (some old, R.label, R.com) R links
theorem still_arrive (σ j old R r M V links gifts) : Still (reader g z wd ω gf) s (arrive enc σ j (.reshare old R r, M) V links gifts)
    (· = (admitted z enc s.book σ j old R links).map fun b => gotOf g z enc gf s.book b j (.reshare old R r, M) V gifts) := by
  rw [arrive_reshare, admitted]
  cases σ.slot _ with
  | none => exact .pure rfl
  | some b =>
    refine (still_checkRecord _ _ _).bind fun _ e => ?_
    subst e; split <;> rename_i c
    · exact .map ((still_gather _ _ _ _ _).imp fun _ e => by simp [Option.filter, c, e])
    · exact .pure (by simp only [Option.filter, c, decide_false]; rfl)
theorem plain_arrive (σ j) (sid : Batch p π) (V links gifts) : Plain (arrive enc σ j sid V links gifts) := by
  have sg (i m σ) : Plain (signedBy enc i m σ) := by cases σ; exacts [trivial, ⟨trivial, fun _ _ => trivial⟩]
  obtain ⟨_ | _ | _, M⟩ := sid
  · trivial
  · trivial
  rw [arrive_reshare]
  cases σ.slot _ with
  | none => trivial
  | some b =>
    refine Path.bind (mid := fun _ => True) (Path.map (Path.each' fun _ => sg ..) fun _ _ => trivial) fun _ _ => ?_
    split; swap; · trivial
    rw [gather_eq]
    refine Path.map (Path.each' fun i => ?_) fun _ _ => trivial
    unfold gatherAt
    rcases gifts i with _ | y
    · trivial
    refine Path.bind (sg ..) fun _ _ => ?_
    split; swap; · trivial
    cases y.1 j
    · trivial
    · exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩
end Gyre.Records
