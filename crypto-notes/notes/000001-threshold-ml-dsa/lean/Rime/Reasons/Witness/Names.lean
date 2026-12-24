import Rime.Reasons.Proof.Base
import Rime.Reasons.Witness.Frame
import Rime.Reasons.Witness.Statement
open Common.Hop Rime.Model Rime.Witness.Controls Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Rime.Reasons.Witness
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Witness
open Rime.Live hiding p0 e1 e2 e3 sig0 parcel0 in1 in2 in3 m3 st st0 vk0 ev_name ev_step
open Rime.Live.Sign.M (F)
open Shared.Games.Lifted.OneH.Live (Path path_bind path_map)
open Shared.Games.Roster.Core.Wit (path_iff path_map_iff chance_pos)
variable {ρ : Row} {α : Type}

section
variable {W : World ρ.n} (g : Control.Table (signer ρ W))
theorem val_orSay (w) (c : Y (signer ρ W) Unit) : Live.val g (orSay w c) = some (if (Live.val g c).isSome then none else some w) := by
  rw [orSay, val_bind, val_attempt]; rfl
theorem val_naming (l) (c : Party (setting ρ W) → Y (signer ρ W) Unit) : Live.val g (naming l c) =
    some ((l.find? fun j => (Live.val g (c j)).isNone).map fun j => .party (number j)) := by
  rw [naming, val_bind, val_failing]; rfl
theorem val_unnamed (l) (c : Party (setting ρ W) → Y (signer ρ W) Unit) : Live.val g (unnamed l c) =
    some ((l.find? fun j => (Live.val g (c j)).isNone).map fun _ => .nobody) := by
  rw [unnamed, val_bind, val_failing]; rfl
theorem find_first {ι : Type} [LinearOrder ι] {l : List ι} (s : l.Pairwise (· < ·)) {p : ι → Bool} {j} (m : j ∈ l) (hj : p j)
    (h : ∀ k ∈ l, k < j → ¬ p k) : l.find? p = some j := by
  induction l with
  | nil => cases m
  | cons a l ih =>
    obtain ⟨u, s⟩ := List.pairwise_cons.1 s
    rcases List.mem_cons.1 m with rfl | m
    · exact List.find?_cons_of_pos hj
    · rw [List.find?_cons_of_neg (h a (by simp) (u j m))]
      exact ih s m fun k hk => h k (by simp [hk])
theorem parties_sorted (G : Setting) : (parties G).Pairwise (· < ·) := List.pairwise_lt_finRange _
theorem below_sorted {G : Setting} (i : Party G) : (Rime.below i).Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
theorem val_deliver {s : Model.State ρ W} {p i a m} (hp : s.description = some p) (hr : s.runs[m]? = some (i, some a)) (hi : i ∉ W.C) (r) :
    Live.val g (why W.C (.deliver m r) s) = (Live.val g (roundKeys i a r)).bind fun k => Live.val g (roundWhy p i k a r) := by
  simp only [why, whyWith, val_bind, val_need, hp, hr, Option.bind_some, val_test, if_pos hi]
attribute [local irreducible] Only in
theorem only_roundKeys (i) (a : Run (setting ρ W)) (r) : Only (roundKeys i a r) := by
  cases a <;> cases r <;> unfold roundKeys <;> try exact .pure _
  · exact (Only.H (x := .draw _ _ .kem) trivial).bind fun _ => .pure _
  · exact Only.bind (Only.mapM fun k => .H (x := .pairKey _) trivial) fun _ => Only.bind (Only.mapM fun D => Only.elim (.pure _) fun k =>
      Only.ite (.H (x := .dealDraw _ (.seed D)) trivial) (.pure _)) fun _ => Only.bind (Only.H (x := .dealDraw _ .root) trivial) fun _ => .pure _
theorem only_deliver (few : ρ.n ≤ 5) {s : Model.State ρ W} (h : ∀ p ∈ s.description, p.name.length < 256) (m r) : Only (why W.C (.deliver m r) s) :=
  .needed fun p e => (Only.need _).bind fun ⟨_, _⟩ => (Only.need _).bind fun _ => (Only.test _).bind fun _ =>
    (only_roundKeys ..).bind fun _ => only_roundWhy few (h p e) ..
end

section
variable {W : World ρ.n} {Φ : Face (signer ρ W)} {g : (z : Φ.Z) → Φ.V z} {x : Tests}
theorem proper_only {K : Whole.Coding (signer ρ W)} (good : ∀ z, Plain z → Whole.Good K z) {p : X (signer ρ W) α}
    (u : Keygen.Asks Plain p) : Whole.Proper (Whole.Good K) Whole.Rare p fun _ => True := by
  induction p with
  | ret b => trivial
  | draw q k ih => exact fun b _ => ih b (u b)
  | ask z k ih => exact ⟨good z u.1, fun r => .inr (ih r (u.2 r))⟩
theorem path_told {D : Type} (t : Tell ρ W D) {y : Move ρ W} {s r s' d} (a : Lifted.OneH.Live.Path g ((Model.answer x y s).via Φ.text) (r, s'))
    (b : Lifted.OneH.Live.Path g ((if refuses y r then t.tell y s else pure t.quiet).via Φ.text) d) : Lifted.OneH.Live.Path g (host t x Φ (.inr y) s) ((r, d), s') := by
  show Lifted.OneH.Live.Path g ((answer t x y s).via Φ.text) _
  rw [answer, Hop.via_bind]
  refine path_bind a ?_
  rw [Hop.via_map]
  exact path_map b
theorem path_asker (t : Tell ρ W (Option Why)) {s l s' y r d u} (vk) (go : Goes g (fun m s => (Model.answer x m s).via Φ.text) s l s')
    (ok : ∀ c ∈ l, refuses c.1 c.2 = false) (last : Lifted.OneH.Live.Path g (host t x Φ (.inr y) s') ((r, d), u)) :
    Lifted.OneH.Live.Path g ((asker Φ l y vk).serve (host t x Φ) s) (d, u) := by
  induction go with
  | nil s => exact path_bind (p := host t x Φ (.inr y) s) last rfl
  | @cons s s₁ _ c o l m _ ih =>
    have q : Lifted.OneH.Live.Path g (host t x Φ (.inr c) s) ((o, t.quiet), s₁) :=
      path_told _ (path_iff.2 m) (by rw [ok ⟨c, o⟩ (by simp)]; exact rfl)
    refine path_bind (p := host t x Φ (.inr c) s) q ?_
    show Lifted.OneH.Live.Path g (Prog.serve _ (if o = o then _ else _) s₁) _
    rw [if_pos rfl]
    exact ih (fun c m => ok c (by simp [m])) last
end

section
variable (C : Finset (Fin ρ.n)) (h : Fin ρ.n)
def bad2 (j : Fin ρ.n) : Party (setting ρ (W0 C h)) → SecondEntry (setting ρ (W0 C h)) × (W0 C h).identity.Sig :=
  update (e2 C h (F ρ)) j (⟨(), 1⟩, toySeed ρ.n j, context "round", B.bytes (B.take 64 (1 : Key)))
def bad3 (j : Fin ρ.n) : Party (setting ρ (W0 C h)) → Parcel (setting ρ (W0 C h)) :=
  update (parcel0 C h (F ρ) h) j (1, (parcel0 C h (F ρ) h j).2)
end
variable {C : Finset (Fin ρ.n)} {h : Fin ρ.n} (x : Tests)
theorem take_one : B.take 64 (1 : Key) ≠ 0 := fun e => by simpa [B.take, B.slice] using congrFun e 0
theorem signed2 (j k : Fin ρ.n) : (bad2 C h j k).2 = ((p0 C h (F ρ)).keys k, context "round", B.bytes (τ0 C h (.h (.round 0 2
    (number (G := setting ρ (W0 C h)) k) (τ0 C h (.h (.entry (.two (bad2 C h j k).1)))))))) := by
  by_cases e : k = j
  · subst e; simp [bad2, toyTable, toyH, p0]
  · simp [bad2, toyTable, toyH, e2, e, sig0, p0]
theorem check2 (j k : Fin ρ.n) (d) : τ0 C h (.h (.coin d k (bad2 C h j k).1.coin)) = (e1 C h (F ρ) k).coin ↔ k ≠ j := by
  by_cases e : k = j
  · subst e; simp [bad2, toyTable, toyH, e1, take_one]
  · simp [bad2, toyTable, toyH, e1, e2, e]
theorem check3 (j : Fin ρ.n) {k : Fin ρ.n} (hk : k < h) : (e3 C h (F ρ) k).tags[(above (G := setting ρ (W0 C h)) k).idxOf h]? =
    some (τ0 C h (.h (.tag (τ0 C h (.h (.pair (bad3 C h j k).1 0 (number (G := setting ρ (W0 C h)) k) (number (G := setting ρ (W0 C h)) h)
      (bad3 C h j k).1))) (bad3 C h j k).2))) ↔ k ≠ j := by
  have t : (e3 C h (F ρ) k).tags[(above (G := setting ρ (W0 C h)) k).idxOf h]? = some 0 := idx' hk
  by_cases e : k = j
  · subst e; simp [bad3, toyTable, toyH, t, parcel0, headD_one, take_one.symm]
  · simp [bad3, toyTable, toyH, t, parcel0, headD_one, e]
theorem shape3 (j : Fin ρ.n) :
    (∀ k ∈ Rime.below (G := setting ρ (W0 C h)) h, (bad3 C h j k).2.length = (Rime.sent k h).length) ∧
    ∀ k, (e3 C h (F ρ) k).tags.length = (above k).length ∧ Listed k (e3 C h (F ρ) k).pairIds (e3 C h (F ρ) k).sessionKey ∧
      (e3 C h (F ρ) k).images.map (·.2.length) = if dealtBy k = [] then none else some (dealtBy k).length := by
  refine ⟨fun k _ => ?_, fun k => ⟨by simp [e3], by simp [Listed, e3], by unfold e3; split <;> simp⟩⟩
  unfold bad3; rw [update_apply]; split
  · subst k; simp [parcel0]
  · simp [parcel0]
theorem fails2 (j : Fin ρ.n) :
    Live.val (τ0 C h) (Model.round x (p0 C h (F ρ)) (toySeed ρ.n h) h (in2 C h (F ρ) h) (.two (bad2 C h j))) = none := by
  simp only [in2, Model.round, Live.val_bind, val_H, Option.bind_some, val_all, val_test_some, decide_eq_true_eq]
  rw [if_neg (c := ∀ a ∈ parties _, τ0 C h (.h (.coin _ a (bad2 C h j a).1.coin)) = (e1 C h (F ρ) a).coin)
    fun a => (check2 j j _).1 (a j (mem_parties _)) rfl]
  simp only [Option.bind_none, Option.bind_fun_none]
theorem why2 {j : Fin ρ.n} (hj : j ≠ h) (k) :
    Live.val (τ0 C h) (roundWhy (p0 C h (F ρ)) h k (in2 C h (F ρ) h) (.two (bad2 C h j))) = some (.party (j + 1)) := by
  simp only [in2, roundWhy, val_firstOf, val_orSay, val_naming, val_unnamed, Live.val_bind, val_H, Option.bind_some, val_test, decide_eq_true_eq]
  rw [if_pos (show bad2 C h j h = e2 C h (F ρ) h from update_of_ne hj.symm ..),
    List.find?_eq_none.2 fun k _ => by simpa using signed2 j k, List.find?_eq_none.2 fun k _ => by simp,
    find_first (parties_sorted _) (mem_parties j) (by simpa using fun c => (check2 j j _).1 c rfl) fun k _ l => by
      simpa using (check2 j k _).2 l.ne]
  rfl
theorem fails3 {j : Fin ρ.n} (hj : j < h) : Live.val (τ0 C h)
    (Model.round x (p0 C h (F ρ)) (toySeed ρ.n h) h (in3 C h (F ρ) h) (.three (e3 C h (F ρ)) (bad3 C h j))) = none := by
  simp only [in3, Model.round, Live.val_bind, val_H, Option.bind_some]
  rw [val_mapM_none _ _ _ j (mem_below.2 hj)]
  · cases Live.val (τ0 C h) (test _) <;> rfl
  · simp only [Live.val_bind, val_H, Option.bind_some, val_test, check3 j hj]
    rw [if_neg (by simp)]; rfl
theorem why3 {j : Fin ρ.n} (hj : j < h) :
    (Live.val (τ0 C h) (roundKeys h (in3 C h (F ρ) h) (.three (e3 C h (F ρ)) (bad3 C h j)))).bind (fun k => Live.val (τ0 C h)
      (roundWhy (p0 C h (F ρ)) h k (in3 C h (F ρ) h) (.three (e3 C h (F ρ)) (bad3 C h j)))) = some (.party (j + 1)) := by
  have key (k) (hk : k < h) : ((Rime.below (G := setting ρ (W0 C h)) h).map fun k => (bad3 C h j k).1).getD
      ((Rime.below (G := setting ρ (W0 C h)) h).idxOf k) 0 = (bad3 C h j k).1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_idxOf (mem_below.2 hk)]; rfl
  simp only [in3, roundKeys, roundWhy, Live.val_bind, val_H, val_pure, Option.bind_some, val_firstOf, val_orSay, val_naming, val_test,
    true_and]
  rw [if_pos (shape3 j), find_first (below_sorted _) (mem_below.2 hj) ?_ fun k m l => ?_]
  · rfl
  · rw [key j hj, if_neg fun c => (check3 j hj).1 c rfl]; rfl
  · rw [key k (mem_below.1 m), if_pos ((check3 j (mem_below.1 m)).2 l.ne)]; simp
theorem rare0 (z) : ¬ Whole.Rare z (τ0 C h z) := match z with | .f y => plain_hash y | .h _ | .a _ | .s _ => id
theorem kept_of (hρ : Rowed ρ) {l s} (go : Goes (τ0 C h) (Controls.answer .all x) (st0 C h (F ρ)) l s) (n : ¬ Witness.Marked s) : Kept s := by
  obtain ⟨w, wired⟩ := Witness.wired (C := C) (h := h)
  have k := (show ρ.n ≤ 5 ∧ ρ.t ≤ 5 ∧ ρ.K ≤ 900 by have := allowed_sizes ρ hρ.listed; omega)
  have S := Whole.sounds.2 ρ hρ.listed _ w wired.1 wired.2.2
  have z : Whole.Sizes w := ⟨wired.1, wired.2.1, k.1, wired.2.2.short⟩
  have i : Kept (st0 C h (F ρ)) := ⟨nofun, nofun, fun _ _ _ _ m => (nomatch m), fun ⟨_, m, _⟩ => nomatch m⟩
  generalize st0 C h (F ρ) = s₀ at go i
  induction go with
  | nil => exact i
  | cons m go ih =>
    exact ih n ((Join.proper_carry (g := τ0 C h) (r := fun z => call z) (fun _ _ => rfl) rare0 (proper_move S z k.2.1 k.2.2 .all x _ _ i)
      _ m).2.resolve_right (free_before go n))
variable (hρ : Rowed ρ) {Φ : Face (signer ρ (W0 C h))} {g : (z : Φ.Z) → Φ.V z} (fo : Witness.Follows Φ (τ0 C h) g) (rp : Repeats Φ (τ0 C h) g)
include hρ fo rp
theorem path_of (t : Tell ρ (W0 C h) (Option Why)) {l s y r s' w} (go : Goes (τ0 C h) (Controls.answer .all x) (st0 C h (F ρ)) l s)
    (ok : ∀ c ∈ l, refuses c.1 c.2 = false) (free : ¬ Witness.Marked s)
    (no : (r, s') ∈ (fixed (τ0 C h) (Controls.answer .all x y s)).support) (hr : refuses y r = true)
    (tidy : ∀ v : Encoding.Wire (setting ρ (W0 C h)), (code v).Sound → Whole.Sizes v → (∀ z, Plain z → Whole.Good (code v) z) →
      Whole.Proper (Whole.Good (code v)) Whole.Rare (t.tell y s) fun _ => True)
    (e : ev (τ0 C h) (t.tell y s) = w) (vk) : Lifted.OneH.Live.Path g ((asker Φ l y vk).serve (host t x Φ) (st0 C h (F ρ))) (w, s') := by
  have go' := (fo.moves _ .all x _ _ first_path go fun a m c => free ⟨a, m, c⟩).1
  have m := rp _ (Controls.answer .all x y s) _
    (fun _ S z ht hk _ => Whole.proper_mono (proper_move S z ht hk .all x y s (kept_of x hρ go free)) fun _ _ => trivial) (path_iff.2 no)
  rw [copies] at go' m
  have say := rp _ (t.tell y s) w (fun v S z _ _ good => tidy v S z good) (path_iff.2 (e ▸ ev_mem _ _))
  exact path_asker t _ go' ok (path_told _ m (by rw [hr]; exact say))
omit hρ rp in
theorem hears_of {t : Tell ρ (W0 C h) (Option Why)} {l y w s'}
    (p : Lifted.OneH.Live.Path g ((asker Φ l y (vk0 C h (F ρ))).serve (host t x Φ) (st0 C h (F ρ))) (some w, s')) : 0 < hears t x Φ l y w :=
  chance_pos fo.support ⟨_, _, fo.first _ first_path, p, decide_eq_true rfl⟩
end Rime.Reasons.Witness
