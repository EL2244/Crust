import MoulinCores.Proof.Engine.LateLeftCells

/-! # The functionality reads a private value only as its owner sends its terms -/
noncomputable section
namespace MoulinCores.Run.LateLeft
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame Over Unread
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {X : F.Rules C C'}

section Programs
variable {o : F.Order} {L : F.Layout C C'}
theorem sum_attempts {z S a w c b} (h : (o.program' L).role z = .sum S a w c b) : o.program = .attempts := by
  have h' : o.role L z = .sum S a w c b := h
  cases z <;> simp only [Order.role] at h' <;> split_ifs at h' with c
  exact c.1
theorem note_attempts {z j a} (h : (o.program' L).role z = .note j a) : o.program = .attempts := by
  have h' : o.role L z = .note j a := h
  cases z <;> simp only [Order.role] at h' <;> split_ifs at h' with c
  exact c.1.1
end Programs

/-- The record with other private values. -/
abbrev withPriv (π : p.Party → Option (F.Index → Vec 6 Fq)) (B : (F.setting C C').Record) : (F.setting C C').Record := { B with priv := π }
section Records
variable {B : (F.setting C C').Record} {o : F.Order} (hr : B.req = o.request (X.layout o)) (π t)
include hr
omit π t in
theorem truth_req (h x x' e) : B.req.prog.truth h x e = B.req.prog.truth h x' e := by rw [hr]; exact truth_priv ..
theorem run_withPriv (x x') : (withPriv π B).run t x = B.run t x' := by
  unfold Record.run; simp only [hr]; exact run_priv ..
theorem allows_withPriv (x x' e) : (withPriv π B).Allows t x e ↔ B.Allows t x' e := by
  unfold Record.Allows; rw [run_withPriv hr π t x x']; rfl
theorem result_withPriv (x x' rid i g got y) : (withPriv π B).result t x rid i g got y = B.result t x' rid i g got y := by
  unfold Record.result; rw [run_withPriv hr π t x x']; rfl
theorem outputs_withPriv (x x' rid) : (withPriv π B).outputs t x rid = B.outputs t x' rid := by
  unfold Record.outputs; rw [run_withPriv hr π t x x']; rfl
theorem enter_withPriv (x i r e y offset u) : (withPriv π B).enter t x i r e y offset u =
    ((B.enter t x i r e y offset u).1, withPriv π (B.enter t x i r e y offset u).2) := by
  unfold Record.enter Record.shownTerms; rw [run_withPriv hr π t x x]; rfl
theorem enter_value (x x' i r e y offset u) (no : ¬ (r = o.sends ∧ i ∈ p.signers o.crew ∧ o.program = .attempts)) :
    B.enter t x i r e y offset u = B.enter t x' i r e y offset u := by
  have hs (z S a w c b) (h : B.req.prog.role z = .sum S a w c b) : ¬ (B.req.prog.round z = r ∧ i ∈ S) := fun d => by
    rw [hr] at h d; obtain ⟨e₁, rfl⟩ := role_sum h; exact no ⟨d.1.symm.trans e₁, d.2, sum_attempts h⟩
  have hn (z a) (h : B.req.prog.role z = .note i a) : B.req.prog.round z ≠ r := fun d => by
    rw [hr] at h d; exact no ⟨d.symm.trans (role_note h).1, (role_note h).2, note_attempts h⟩
  have truth : B.req.prog.truth (B.hand t) (fun _ => x) e = B.req.prog.truth (B.hand t) (fun _ => x') e := by rw [hr]; exact truth_priv ..
  unfold Record.enter
  refine Prod.ext (funext fun z => ?_) ?_
  · dsimp only
    split
    · rename_i h; rw [if_neg (hs z _ _ _ _ _ h), if_neg (hs z _ _ _ _ _ h)]
    · split_ifs with c
      · split
        · rw [truth]
        · rename_i j value h
          split_ifs with d
          · exact absurd c (hn z value (d ▸ h))
          · rfl
        · rfl
      · rfl
  · dsimp only
    congr 1
    · funext z
      split
      · rename_i h; rw [if_neg (hs z _ _ _ _ _ h), if_neg (hs z _ _ _ _ _ h)]
      · rfl
    · funext z
      congr 1
      split_ifs with c
      · split
        · rw [truth]
        · rename_i j value h
          split_ifs with d
          · exact absurd c (hn z value (d ▸ h))
          · rfl
        · rfl
      · rfl
end Records

/-! ## Records patched by the cells -/
variable (key : Key) (m : F.Order × p.Party → F.Index → Pair)
/-- The private values, with those of waiting signers taken from the cells. -/
def privs (B : (F.setting C C').Record) (j : p.Party) : Option (F.Index → Vec 6 Fq) := match B.x with
  | .inl o => if Waits B o j then some fun a => image key.1.2 (m (o, j) a) else B.priv j
  | .inr _ => B.priv j
def patchB (B : (F.setting C C').Record) : (F.setting C C').Record := withPriv (privs key m B) B
def patchF (f : (F.setting C C').Func) : (F.setting C C').Func := { f with records := fun rid => (f.records rid).map (patchB key m) }
variable {key m}
theorem privs_none (B : (F.setting C C').Record) (j) : privs key m B j = none ↔ B.priv j = none := by
  unfold privs; split
  · split_ifs with c
    · simp [c.2.2.1]
    · rfl
  · rfl
theorem privs_some (B : (F.setting C C').Record) (j) : (privs key m B j).isSome = (B.priv j).isSome := by
  have := privs_none (key := key) (m := m) B j
  cases a : privs key m B j <;> cases b : B.priv j <;> simp_all
theorem joined_patch (B : (F.setting C C').Record) : (patchB key m B).Joined ↔ B.Joined :=
  forall₃_congr fun j _ _ => by rw [show (patchB key m B).priv j = privs key m B j from rfl, privs_some]
theorem patch_note (f : (F.setting C C').Func) (rid B) : (patchF key m f).note rid (patchB key m B) = patchF key m (f.note rid B) := by
  unfold Func.note patchF
  congr 1
  funext rid'
  by_cases a : rid' = rid
  · subst a; simp
  · simp [update_of_ne a]
/-- A change of a record that leaves the input, the private values and the waiting signers as they are. -/
theorem privs_congr {B B' : (F.setting C C').Record} (hx : B'.x = B.x) (hp : B'.priv = B.priv)
    (hg : ∀ o j, B.x = .inl o → o.program = .attempts → j ∈ p.signers o.crew → (B'.given j o.sends = none ↔ B.given j o.sends = none)) :
    privs key m B' = privs key m B := funext fun j => by
  unfold privs; rw [hx, hp]
  split
  · rename_i o e
    refine if_congr ?_ rfl rfl
    unfold Waits; rw [hp]
    exact and_congr_right fun a => and_congr_right fun b => and_congr_right fun _ => hg o j e a b
  · rfl
theorem patchF_off {f : (F.setting C C').Func} {a} (h : ¬ Pending f a.1 a.2) (c) : patchF key (update m a c) f = patchF key m f := by
  have e (rid) : (f.records rid).map (patchB key (update m a c)) = (f.records rid).map (patchB key m) := by
    cases hB : f.records rid with
    | none => simp only [Option.map_none]
    | some B =>
      have : privs key (update m a c) B = privs key m B := funext fun j => by
        unfold privs; split
        · rename_i o e
          split_ifs with w
          · rw [update_of_ne (show (o, j) ≠ a from fun d => h (by subst d; exact ⟨rid, B, hB, e, w⟩))]
          · rfl
        · rfl
      simp only [Option.map_some, patchB, this]
  simp only [patchF, e]

theorem put_two {G : Setting} {β : Type} {s : G.H → ℕ → Option β} {i r b l t} : put s i r (some b) l t = none ↔ ¬ (l = i ∧ r = t) ∧ s l t = none := by
  unfold Setting.put
  by_cases a : l = i
  · subst a
    by_cases b : r = t
    · subst b; simp
    · simp [update_of_ne (Ne.symm b), b]
  · simp [update_of_ne a, a]
/-- The call is an entry of a signer's terms. -/
def Terms (f : (F.setting C C').Func) : (F.setting C C').Adv → Prop | .enter j m .. => ∃ y, Next f j m y | _ => False
theorem adversary_patch (g : Given X) {f} (h : Inv X f) (z) (hz : ¬ Terms f z) :
    adversary X.matching z (patchF key m f) = (fun r => (r.1, patchF key m r.2)) <$> adversary X.matching z f := by
  have recs (rid) : (patchF key m f).records rid = (f.records rid).map (patchB key m) := rfl
  have st : (patchF key m f).stand = f.stand := rfl
  have en : (patchF key m f).entry = f.entry := rfl
  cases z with
  | hash z => simp only [adversary, Functor.map_map]
  | fix k => rfl
  | points => rfl
  | go i n =>
    simp only [adversary, map_pure, recs, st]
    congr 2
    split
    · rename_i rid _
      cases f.records rid with
      | none => rfl
      | some B => simp only [Option.map_some, joined_patch]; split_ifs <;> rfl
    · rfl
  | name rid e =>
    simp only [adversary, map_pure, recs]
    congr 2
    cases f.records rid with
    | none => rfl
    | some B =>
      simp only [Option.map_some, joined_patch]
      show (if B.Joined ∧ B.stage < B.req.prog.span then _ else _) = _
      split_ifs
      · exact patch_note (key := key) (m := m) f rid { B with
          named := fun z => if B.req.prog.round z = B.stage + 1 ∧ B.req.prog.target z = none then e z else B.named z, stage := B.stage + 1 }
      · rfl
  | «show» rid places =>
    simp only [adversary, map_pure, recs]
    congr 2
    funext z
    cases hB : f.records rid with
    | none => rfl
    | some B =>
      obtain ⟨-, o, -, -, hr⟩ := h.records rid B hB
      have ex : (∃ j x, (patchB key m B).priv j = some x) ↔ ∃ j x, B.priv j = some x := exists_congr fun j => by
        rw [← Option.isSome_iff_exists, ← Option.isSome_iff_exists]; exact Eq.to_iff (congrArg (· = true) (privs_some B j))
      simp only [Option.map_some]
      split_ifs with a b b
      · show B.req.prog.truth _ _ ((withPriv (privs key m B) B).run _ _) z = _
        rw [run_withPriv hr _ _ _ b.2.2.2.2.choose_spec.choose]
        exact congrFun (truth_req hr ..) z
      · exact absurd ⟨(joined_patch B).1 a.1, a.2.1, a.2.2.1, a.2.2.2.1, ex.1 a.2.2.2.2⟩ b
      · exact absurd ⟨(joined_patch B).2 b.1, b.2.1, b.2.2.1, b.2.2.2.1, ex.2 b.2.2.2.2⟩ a
      · rfl
  | spoil rid =>
    simp only [adversary, map_pure, recs]
    congr 1
    cases hB : f.records rid with
    | none => rfl
    | some B =>
      obtain ⟨-, o, -, -, hr⟩ := h.records rid B hB
      simp only [Option.map_some]
      rw [if_neg fun c => c.1 (show B.req.prog.Sealed from hr ▸ g.sealed o), if_neg fun c => c.1 (hr ▸ g.sealed o)]
  | enter i n e offset =>
    simp only [adversary, recs, st, en]
    split
    · rename_i rid r y hs hy
      cases hB : f.records rid with
      | none => rfl
      | some B =>
        obtain ⟨-, o, hx, -, hr⟩ := h.records rid B hB
        simp only [Option.map_some]
        have := privs_some (key := key) (m := m) B i
        rw [show (patchB key m B).priv i = privs key m B i from rfl]
        cases a : privs key m B i <;> cases b : B.priv i <;> simp only [a, b, Option.isSome_some, Option.isSome_none] at this ⊢
        · rfl
        · cases this
        · cases this
        · rename_i x x'
          show (if i ∈ B.req.prog.preparers ∧ r ≤ B.req.prog.depth + 1 ∧ r ≤ B.stage + 1 then _ else _) = _
          split_ifs with c
          · have no : ¬ (r = o.sends ∧ i ∈ p.signers o.crew ∧ o.program = .attempts) := fun d =>
              hz ⟨(rid, B, o), d.1 ▸ hs, hB, hx, d.2.2, d.2.1, by have := c.2.2; have := d.1; dsimp only; omega⟩
            rw [Functor.map_map]
            congr 1
            funext u
            rw [patchB, enter_withPriv hr, enter_value hr _ x x' _ _ _ _ _ _ no]
            refine Prod.ext rfl ?_
            have q := privs_congr (key := key) (m := m) (B := B)
              (B' := (B.enter (f.streams B.req.prog rid) x' i r (B.extend i r e) () offset u).2) rfl rfl fun o' j e' a' b' => by
                obtain rfl := Sum.inl.inj (e'.symm.trans hx)
                exact (put_two (G := F.setting C C') (s := B.given) (i := i) (r := r) (l := j)).trans ⟨(·.2), fun w => ⟨fun (d : j = i ∧ r = _) => no ⟨d.2, d.1 ▸ b', a'⟩, w⟩⟩
            have := patch_note (key := key) (m := m) f rid (B.enter (f.streams B.req.prog rid) x' i r (B.extend i r e) () offset u).2
            rw [patchB, q] at this
            exact congrArg (fun s : (F.setting C C').Func => { s with stand := put f.stand i n (.going rid (r + 1)), entry := put f.entry i n none }) this
          · rfl
    · rfl
  | judge i n o =>
    simp only [adversary, map_pure, recs, st]
    congr 2
    split
    · rename_i rid r g' e got y hs
      cases hB : f.records rid with
      | none => rfl
      | some B =>
        obtain ⟨-, o, hx, -, hr⟩ := h.records rid B hB
        simp only [Option.map_some]
        have := privs_some (key := key) (m := m) B i
        rw [show (patchB key m B).priv i = privs key m B i from rfl]
        cases a : privs key m B i <;> cases b : B.priv i <;> simp only [a, b, Option.isSome_some, Option.isSome_none] at this ⊢
        · rfl
        · cases this
        · cases this
        · rename_i x x'
          rw [patchB, allows_withPriv hr _ _ x x', result_withPriv hr _ _ x x', outputs_withPriv hr _ _ x x']
          by_cases c : B.Allows (f.streams B.req.prog rid) x' e ∧ B.first.elim (f.made g' = none) fun a => a.1 = g'
          · rw [if_pos c, if_pos (by exact c)]
            have := patch_note (key := key) (m := m) f rid { B with first := some (g', (B.first.map (·.2)).getD y) }
            exact congrArg (fun s : (F.setting C C').Func => ({ s with
              stand := put f.stand i n (.passed (B.result (f.streams B.req.prog rid) x' rid i g' got ((B.first.map (·.2)).getD y)))
              made := update f.made g' (some (B.outputs (f.streams B.req.prog rid) x' rid))
              holds := fun j g₁ => f.holds j g₁ ∨ (j = i ∧ g₁ = g') } : (F.setting C C').Func)) this
          · rw [if_neg c, if_neg (by exact c)]; rfl
    all_goals rfl

theorem loosened_patch {f} (h : Inv X f) (rid τ) : loosened (patchF key m f) rid τ = loosened f rid τ := by
  unfold loosened
  rw [show (patchF key m f).records rid = (f.records rid).map (patchB key m) from rfl]
  cases hB : f.records rid with
  | none => rfl
  | some B =>
    obtain ⟨-, o, -, -, hr⟩ := h.records rid B hB
    simp only [Option.map_some, patchB, run_withPriv hr _ _ 0 0]
    rfl
theorem adv_patch (g : Given X) {f} (h : Inv X f) (z) (hz : ¬ Terms f z) :
    adv X z (patchF key m f) = (fun r => (r.1, patchF key m r.2)) <$> adv X z f := by
  cases z
  case «show» rid places =>
    have := adversary_patch (key := key) (m := m) g (h.hid (update f.hid rid (loosened f rid (Draws.tau F rid)))) (.show rid places) id
    simp only [adv, loosened_patch h, Functor.map_map]
    exact (congrArg (_ <$> ·) this).trans (Functor.map_map ..)
  case judge i n o =>
    have e : fitted (patchF key m f) i n = patchF key m (fitted f i n) := by
      unfold fitted
      rw [show (patchF key m f).stand = f.stand from rfl]
      split
      · rw [loosened_patch h]; rfl
      · rfl
    simp only [adv, e, adversary_patch g (fitted_eq f i n ▸ h.hid _ : Inv X (fitted f i n)) (.judge i n o) id, Functor.map_map]
    rfl
  all_goals exact adversary_patch g h _ hz

end MoulinCores.Run.LateLeft
