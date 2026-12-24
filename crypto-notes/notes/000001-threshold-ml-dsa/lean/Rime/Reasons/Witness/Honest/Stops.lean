import Rime.Reasons.Witness.Honest.Key
import Rime.Reasons.Witness.Honest.Turns
open Rime.Model Rime.Reasons.Formulas Rime.Witness.Honest Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Rime.Reasons.Witness.HonestRun
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live Rime.Witness.Controls
open Rime.Witness.Honest (Rite)
open Rime.Witness.Honest.Meet (vals vals_cm offer_path commit_path reveal_path sign_path content pickAt muAt)
open Shared.Games.Lifted.OneH.Live (Path)
open Shared.Games.Roster.Core.Wit (path_iff path_bind_iff path_map_iff path_each_iff)
attribute [local irreducible] keyCheck gaussianSample
variable {ρ : Row} {W : World ρ.n} {g : (z : Ora (signer ρ W)) → z.Ans} {x : Tests}

theorem opening_at (hC : W.C = ∅) {vk s} (h : Lifted.OneH.Live.Path g setup (vk, s)) : s.description = none ∧ s.runs = [] ∧ s.processes = [] ∧ s.vk = vk ∧
    ∀ i, vk i = some (W.identity.gen (g (.h (.identity (s.seed i))))).1 := by
  obtain ⟨seed, -, h⟩ := h
  obtain ⟨xi, a, b⟩ := path_bind_iff.1 (show Lifted.OneH.Live.Path g (each ρ.n _ >>= _) _ from h)
  cases b
  refine ⟨rfl, rfl, rfl, rfl, fun i => ?_⟩
  have := path_each_iff.1 a i
  rw [if_pos (by simp [hC])] at this
  exact congrArg (Option.map _) (Eq.symm this)
def Good (x : Tests) (o : Except (Turn × (Fin ρ.n → Option Why)) Unit) (_ : Model.State ρ W) : Prop := ∀ t w, o = .error (t, w) →
  (∃ i, (w i).isSome) ∧ (∀ i, ∀ v ∈ w i, t.Shows v) ∧ (Passes W → ¬ x.zeros → t = .commit ∨ t = .sign)
theorem good {t w} {s : Model.State ρ W} (a : ∃ i, (w i).isSome) (b : ∀ i, ∀ v ∈ w i, Turn.Shows t v)
    (c : Passes W → ¬ x.zeros → t = .commit ∨ t = .sign) : Good x (.error (t, w)) s := by
  rintro _ _ ⟨⟩; exact ⟨a, b, c⟩
theorem commit_void {k : Group (setting ρ W)} {a : Held (setting ρ W)} {s : Store ρ W} {hd salt o} (e : s.offered hd)
    (n : ¬ ∀ j, ((vals g k a hd salt).nonce j).isSome)
    (h : Lifted.OneH.Live.Path (Meet.hand g a) (Model.session k a.toShare (.commit hd salt) s) o) : o.1 = none := by
  rw [Model.session, if_pos e] at h
  replace h := (Meet.sure_bind (Sign.M.nd_values k _ hd salt)).1 h
  erw [if_neg n] at h
  cases h; rfl
theorem sign_void {k : Group (setting ρ W)} {a : Held (setting ρ W)} {s : Store ρ W} {hd v c sd o} (e : s.revealed hd = some (v, c))
    (n : ∀ y, pickAt (fun y => g (.f y)) k.A k.key ρ.hidden c.mu y = none)
    (h : Lifted.OneH.Live.Path (Meet.hand g a) (Model.session k a.toShare (.sign hd sd) s) o) : o.1 = none := by
  simp only [Model.session, e] at h
  replace h := (Meet.sure_bind (by exact Sign.nd_each _ _ fun _ => Sign.nd_ite _ (Sign.nd_call _) trivial)).1 h
  split at h
  · replace h := (Meet.sure_bind (by exact Sign.nd_each _ _ fun _ => Meet.nd_steer (fun _ => Sign.nd_call _) _ _ _ _ _)).1 h
    rw [if_neg] at h
    · cases h; rfl
    rintro ⟨j, u⟩
    rw [Masked.picks, Sign.ev_each] at u
    beta_reduce at u
    rw [Meet.ev_pick' (φ := fun y => g (.f y)) fun _ => rfl, n] at u
    cases u
  · cases h; rfl
def Ended (g : (z : Ora (signer ρ W)) → z.Ans) (k : Group (setting ρ W)) (a : Fin ρ.n → Held (setting ρ W)) (S : SignerSet (setting ρ W)) (m : Bytes)
    (o : Except (Turn × (Fin ρ.n → Option Why)) Unit) (_ : Model.State ρ W) : Prop :=
  let pick := pickAt (fun y => g (.f y)) k.A k.key ρ.hidden (muAt (fun y => g (.f y)) k.pk m)
  (∀ t w, o = .error (t, w) → (∃ i, (w i).isSome) ∧ (∀ i, ∀ v ∈ w i, t.Shows v) ∧
    (t = .commit ∧ ¬ (∀ i hd salt j, ((vals g k (a i) hd salt).nonce j).isSome) ∨ t = .sign ∧ ¬ (0 < ρ.K ∧ ∀ y, (pick y).isSome) ∧
      ((∀ y, pick y = none) → w = fun i => if i ∈ S.1 then some .refused else none))) ∧
  (o = .ok () → (∀ y, pick y = none) → S.1 = ∅)
theorem meets (hC : W.C = ∅) {k : Group (setting ρ W)} {a : Fin ρ.n → Held (setting ρ W)} (ha : ∀ i, (a i).i = i) (S : SignerSet (setting ρ W))
    {ctx : Bytes} (len : ctx.length < 256) (msg) (salt : Fin ρ.n → Key) {s} (pr : Procs k a s) :
    After g (answer (reasons W) x) (do
      let hd ← signers .offer S (fun _ => .offer) fun _ => id
      let c ← signers .commit S (fun i => .commit (hd i) (salt i)) fun _ => id
      let sd ← signers .reveal S (fun i => .reveal (hd i) S (fun j => (c j).1) (∑ j ∈ S.1, (c j).2.1) ctx msg) fun _ => id
      let _ ← signers .sign S (fun i => .sign (hd i) sd) fun _ => id : Carrier ρ W Unit).run s (Ended g k a S (format ctx msg)) := by
  have free (i : Fin ρ.n) : i ∉ W.C := by simp [hC]
  refine after_together (requests S (fun _ _ => True) (fun _ v k => ∃ hd, v.1 = some hd ∧ k.offered hd) pr (fun _ _ => trivial)
    fun i _ s _ _ o p => offer_path p) (fun r s hd e ⟨pr, h⟩ => ?_) fun r _ ⟨_, h⟩ ⟨i, e⟩ => ?_
  swap
  · by_cases m : i ∈ S.1
    · obtain ⟨_, u, -⟩ := (h i).1 m; rw [u] at e; cases e
    · rw [(h i).2 m] at e; cases e
  let v (i) := vals g k (a i) (hd i) (salt i)
  refine after_together (requests S (fun i k => k.offered (hd i)) (fun i y k => (y = (none, some .nobody) ∧ ¬ ∀ j, ((v i).nonce j).isSome) ∨
    (y.2 = none ∧ (∃ c ∈ y.1, c.1 = (v i).commit) ∧ k.committed (hd i) = some (v i))) pr
    (fun i m => by obtain ⟨_, u, o⟩ := (h i).1 m; cases (e i).symm.trans u; exact o) fun i _ s pr o₀ o p => ?_)
    (fun r s c e ⟨pr, h⟩ => ?_) fun r _ ⟨_, h⟩ ⟨i, e⟩ => ?_
  · by_cases n : ∀ j, ((v i).nonce j).isSome
    · obtain ⟨⟨_, a⟩, b⟩ := commit_path o₀ n p
      exact .inr ⟨by rw [a]; rfl, ⟨_, a, rfl⟩, b⟩
    · refine .inl ⟨?_, n⟩
      rw [commit_void o₀ n p]
      simp only [why, whyWith, sessionWhy, val_bind, val_need, pr i, Option.bind_some, val_test, o₀, if_true, val_pure]
      rw [if_pos (free _)]; rfl
  swap
  · have m : i ∈ S.1 := by by_contra m; rw [(h i).2 m] at e; cases e
    obtain ⟨u, void⟩ := ((h i).1 m).resolve_right fun ⟨_, ⟨_, u, _⟩, _⟩ => by cases e.symm.trans u
    refine ⟨?_, nofun⟩
    rintro _ _ ⟨⟩
    beta_reduce
    refine ⟨⟨i, by rw [u]; rfl⟩, fun j y m => ?_, .inl ⟨rfl, fun all => void (all _ _ _)⟩⟩
    by_cases n : j ∈ S.1
    · obtain ⟨u, -⟩ | ⟨u, -⟩ := (h j).1 n <;> rw [u] at m <;> cases m; rfl
    · rw [(h j).2 n] at m; cases m
  have cm (i) (m : i ∈ S.1) : (c i).1 = (v i).commit ∧ (s.kept i).committed (hd i) = some (v i) := by
    obtain ⟨u, -⟩ | ⟨-, ⟨_, u, a⟩, b⟩ := (h i).1 m
    · have := e i; rw [u] at this; cases this
    · cases (e i).symm.trans u; exact ⟨a, b⟩
  let con := content g k S (fun j => (c j).1) (∑ j ∈ S.1, (c j).2.1) (format ctx msg)
  refine after_together (requests S (fun i k => k.committed (hd i) = some (v i)) (fun i y k => y.1 = some (v i).sd ∧
    k.revealed (hd i) = some (v i, con)) pr (fun i m => (cm i m).2) fun i m s pr o₀ o p =>
      have a := reveal_path o₀ ((ha i).symm ▸ m) len ((ha i).symm ▸ (cm i m).1) p; ⟨a.1, a.2.1⟩)
    (fun r s sd e ⟨pr, h⟩ => ?_) fun r _ ⟨_, h⟩ ⟨i, e⟩ => ?_
  swap
  · by_cases m : i ∈ S.1
    · cases e.symm.trans ((h i).1 m).1
    · rw [(h i).2 m] at e; cases e
  have opens (j) (n : j ∈ S.1) : g (.s (.commit k.gid j (sd j))) = ((c j).1, (v j).pad) := by
    have := vals_cm g k (a j) (hd j) (salt j)
    rw [ha] at this
    rw [Option.some.inj ((e j).symm.trans ((h j).1 n).1), (cm j n).1]; exact this
  refine after_together (requests S (fun i k => k.revealed (hd i) = some (v i, con)) (fun i y _ =>
    y.2 = (if y.1.isNone then some .refused else none) ∧ ((0 < ρ.K ∧
      ∀ y, (pickAt (fun y => g (.f y)) k.A k.key ρ.hidden (muAt (fun y => g (.f y)) k.pk (format ctx msg)) y).isSome) → y.1.isSome) ∧
      ((∀ y, pickAt (fun y => g (.f y)) k.A k.key ρ.hidden (muAt (fun y => g (.f y)) k.pk (format ctx msg)) y = none) → y.1 = none))
    pr (fun i m => ((h i).1 m).2) fun i m s pr o₀ o p => ⟨?_, fun ⟨pos, all⟩ => ?_, fun n => sign_void o₀ n p⟩)
    (fun _ _ _ e ⟨_, h⟩ => after_pure ⟨nofun, fun _ n => eq_empty_of_forall_notMem fun i m => by
      cases (e i).symm.trans (((h i).1 m).2.2 n)⟩) fun r _ ⟨_, h⟩ ⟨i, e⟩ => ?_
  · rw [(values ρ W g W.C s).2.2 _ _ _ _ _ _ _ (pr i) (free _) o₀, Formulas.sign, List.find?_eq_none.2 fun j n u => ?_]
    · rfl
    · refine of_decide_eq_true u ?_
      exact congrArg Prod.fst (opens j (of_decide_eq_true (List.mem_filter.1 n).2))
  · obtain ⟨_, _, u, -⟩ := sign_path (pad := fun j => (v j).pad) o₀ opens (fun _ => rfl) ⟨⟨0, pos⟩, all _⟩ p
    exact u ▸ rfl
  · have m : i ∈ S.1 := by by_contra m; rw [(h i).2 m] at e; cases e
    refine ⟨?_, nofun⟩
    rintro _ _ ⟨⟩
    beta_reduce
    refine ⟨⟨i, by rw [((h i).1 m).1, e]; rfl⟩, fun j y m => ?_, .inr ⟨rfl, fun all =>
      Bool.false_ne_true (e ▸ ((h i).1 m).2.1 all :), fun none => funext fun j => ?_⟩⟩
    · by_cases n : j ∈ S.1
      · rw [((h j).1 n).1] at m; split at m <;> cases m; rfl
      · rw [(h j).2 n] at m; cases m
    · split
      · next n => rw [((h j).1 n).1, ((h j).1 n).2.2 none]; rfl
      · next n => rw [(h j).2 n]
theorem stops_at : ∀ ρ ∈ allowed, ∀ W : World ρ.n, W.C = ∅ → ∀ g, Serves g → ∀ x p S ctx msg salt t w,
    p.name.length < 256 → Injective p.keys → List.length ctx < 256 → CanEnd (W := W) g x p S ctx msg salt (.error (t, w)) →
    (∃ i, (w i).isSome) ∧ (∀ i, ∀ v ∈ w i, t.Shows v) ∧ (Passes W → ¬ x.zeros → t = .commit ∨ t = .sign) := by
  intro ρ hρ W hC g w x p S ctx msg salt t₀ u lab inj len ⟨vk, s, s', h₀, keys, run⟩
  have t := (by decide +kernel : ∀ ρ ∈ allowed, 1 ≤ ρ.t ∧ ρ.t ≤ ρ.n) ρ hρ
  obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := opening_at hC (path_iff.2 h₀)
  let d₀ : Rite ρ W := ⟨g, p, s.seed, 0, 0, w⟩
  have l : d₀.Listed := fun i => Option.some.inj ((keys i).symm.trans (a₅ i))
  refine (?_ : After g (answer (reasons W) x) (carrier p S ctx msg salt).run s (Good x)) _ s' (path_iff.2 run) t₀ u rfl
  refine after_bind (p := Except.ok <$> call (Move.name p)) (after_call fun r s₁ e => ?_)
  obtain rfl : s₁ = { s with description := p } :=
    (congrArg Prod.snd (Eq.symm e)).trans (if_pos ⟨a₁, lab, inj, fun j _ => a₄ ▸ keys j⟩)
  refine after_together (starts d₀ hC (fun _ _ => rfl) ⟨rfl, rfl, a₃⟩ a₂) (fun r s v e ⟨b, rs, k⟩ => ?_)
    fun r _ ⟨_, _, k⟩ ⟨i, e⟩ => by rw [(k i).1] at e; cases e
  let d₁ : Rite ρ W := { d₀ with r := rs }
  let d : Rite ρ W := { d₁ with N := fun C => (Live.val g (piece (d₁.seedOf C) d₁.toss.2 C)).getD 0 }
  obtain rfl : v = d.e₁ := funext fun i => by have := e i; rw [(k i).1] at this; exact (Option.some.inj this).symm
  refine after_together (delivers d hC (a := d.a₁) b fun j => (k j).2) (fun r s v e ⟨b, k⟩ => ?_)
    fun r _ ⟨_, k⟩ ⟨i, e⟩ => by have := (k i).1; rw [d.val_one] at this; rw [this] at e; cases e
  simp only [d.val_one] at k
  obtain rfl : v = d.e₂ := funext fun i => by have := e i; rw [(k i).1] at this; exact (Option.some.inj this).symm
  have drawn (h : ∀ C j, dealer C = some j → (Live.val g (piece (d.sp j C) d.toss.2 C)).isSome) : d.Drawn := fun C j hj => by
    obtain ⟨y, q⟩ := Option.isSome_iff_exists.1 (h C j hj)
    refine q.trans (congrArg some ?_)
    show y = (Live.val g (piece (d₁.seedOf C) d₁.toss.2 C)).getD 0
    rw [Rite.seedOf, hj]; exact (congrArg (Option.getD · 0) q).symm
  have two (n : d.Drawn) (i) {o} (h : Live.val d.g (Model.round x d.p (d.seed i) i (d.a₂ i) (.two d.e₂)) = some o) :=
    Option.some.inj ((round_under x _ _ _ _ _ o h).symm.trans (d.val_two i l n _))
  refine after_together (delivers d hC (a := d.a₂) b fun j => (k j).2) (fun r s v e ⟨b, k⟩ => ?_) fun r _ ⟨_, k⟩ ⟨i, e⟩ => ?_
  swap
  · have say (j) : (r j).2 = if (Live.val d.g (Model.round x d.p (d.seed j) j (d.a₂ j) (.two d.e₂))).isNone then some .nobody else none := by
      rw [(k j).1, if_pos (show Shaped j (.two d.e₂) from trivial), (why_two d j).resolve_right (not_not.2 l)]
    have fails : ∃ j, Live.val d.g (Model.round x d.p (d.seed j) j (d.a₂ j) (.two d.e₂)) = none := by
      by_contra! c
      have n := drawn fun C j hj => let ⟨_, q⟩ := Option.ne_none_iff_exists'.1 (c j); two_drawn d j x q C (mem_led hj)
      obtain ⟨o, q⟩ := Option.ne_none_iff_exists'.1 (c i)
      rw [(k i).1, q, two n i q] at e; cases e
    obtain ⟨j, q⟩ := fails
    refine good ⟨j, by rw [say, q]; rfl⟩ (fun j y m => by rw [say] at m; split at m <;> cases m; rfl) fun ⟨_, h₁, h₂⟩ off => ?_
    obtain ⟨_ | _, em⟩ := x
    · rw [d.val_two j l (drawn fun C k _ => by
        obtain ⟨_, _, _, q⟩ := piece_passes (g := g) hρ h₁ h₂ (d.sp k C) d.toss.2 C; rw [q]; rfl)] at q
      cases q
    · exact (off rfl).elim
  have some₂ (j) : ∃ o, Live.val d.g (Model.round x d.p (d.seed j) j (d.a₂ j) (.two d.e₂)) = some o :=
    Option.ne_none_iff_exists'.1 fun q => by have := e j; rw [(k j).1, q] at this; cases this
  have n := drawn fun C j hj => let ⟨_, q⟩ := some₂ j; two_drawn d j x q C (mem_led hj)
  have eq₂ (j) := let ⟨_, q⟩ := some₂ j; q.trans (congrArg some (two n j q))
  simp only [eq₂] at k
  obtain rfl : v = fun i => (d.e₃ i, (above i).map fun j => (d.out i j).1) :=
    funext fun i => by have := e i; rw [(k i).1] at this; exact (Option.some.inj this).symm
  refine after_together (delivers d hC (a := d.a₃) (r := fun i => .three d.e₃ (d.parcel i)) b fun j => (k j).2)
    (fun r s v e ⟨b, k⟩ => ?_) fun r _ ⟨_, k⟩ ⟨i, e⟩ => by have := (k i).1; rw [d.val_three] at this; rw [this] at e; cases e
  simp only [d.val_three] at k
  obtain rfl : v = d.e₄ := funext fun i => by have := e i; rw [(k i).1] at this; exact (Option.some.inj this).symm
  have four (c : d.Checked) (i) {o} (h : Live.val d.g (Model.round x d.p (d.seed i) i (d.a₄ i) (.four d.e₄)) = some o) :=
    Option.some.inj ((round_under x _ _ _ _ _ o h).symm.trans (d.val_four i t n c _))
  refine after_together (delivers d hC (a := d.a₄) b fun j => (k j).2) (fun r s v e ⟨b, k⟩ => ?_) fun r _ ⟨_, k⟩ ⟨i, e⟩ => ?_
  swap
  · have say (j) : (r j).2 = if (Live.val d.g (Model.round x d.p (d.seed j) j (d.a₄ j) (.four d.e₄))).isNone then
        some (if Fine d j then .nobody else .keyCheck) else none := by
      rw [(k j).1, if_pos (show Shaped j (.four d.e₄) from fun j => by rw [Rite.e₄]; split <;> simp [*]), why_four d j t n]
    have fails : ∃ j, Live.val d.g (Model.round x d.p (d.seed j) j (d.a₄ j) (.four d.e₄)) = none := by
      by_contra! c
      have f : d.Checked := fun j => let ⟨_, q⟩ := Option.ne_none_iff_exists'.1 (c j); four_fine d j t n x q
      obtain ⟨o, q⟩ := Option.ne_none_iff_exists'.1 (c i)
      rw [(k i).1, q, four f i q] at e; cases e
    obtain ⟨j, q⟩ := fails
    refine good ⟨j, by rw [say, q]; rfl⟩ (fun j y m => ?_) fun ⟨_, h₁, h₂⟩ off => ?_
    · rw [say] at m; split at m <;> cases m
      split; exacts [.inl rfl, .inr rfl]
    obtain ⟨_ | _, em⟩ := x
    · rw [d.val_four j t n fun i S m => h₂ _ i S m fun C _ => by
        obtain ⟨k, hk⟩ := lead_some (G := setting ρ W) t.1 t.2 C
        obtain ⟨_, a, b, q⟩ := piece_passes (g := g) hρ h₁ h₂ (d.sp k C) d.toss.2 C
        exact ⟨a, b, congrArg Prod.snd (Option.some.inj ((n C k hk).symm.trans q))⟩] at q
      cases q
    · exact (off rfl).elim
  have some₄ (j) : ∃ o, Live.val d.g (Model.round x d.p (d.seed j) j (d.a₄ j) (.four d.e₄)) = some o :=
    Option.ne_none_iff_exists'.1 fun q => by have := e j; rw [(k j).1, q] at this; cases this
  have c : d.Checked := fun j => let ⟨_, q⟩ := some₄ j; four_fine d j t n x q
  have eq₄ (j) := let ⟨_, q⟩ := some₄ j; q.trans (congrArg some (four c j q))
  simp only [eq₄] at k
  obtain rfl : v = fun i => (d.vw₄, d.pub, d.closed i) :=
    funext fun i => by have := e i; rw [(k i).1] at this; exact (Option.some.inj this).symm
  have back := recovers (x := x) (read := fun b => if b then some () else none) d hC b fun i => d.val_recover i t n c l
  refine after_together back (fun r s _ _ ⟨pr, _⟩ => (meets hC (fun _ => rfl) S len msg salt pr).mono fun o _ h t w e =>
    (h.1 t w e).imp_right (And.imp_right fun c _ _ => c.imp And.left And.left)) fun r _ ⟨_, k⟩ ⟨i, e⟩ => ?_
  rw [k i] at e; cases e
theorem stops : Stops := fun ρ hρ W hC w g => stops_at ρ hρ W hC g (serves w g)
end Rime.Reasons.Witness.HonestRun
