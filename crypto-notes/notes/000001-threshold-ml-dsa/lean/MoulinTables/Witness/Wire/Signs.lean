import MoulinTables.Witness.Wire.Run.Joined
import MoulinTables.Witness.Rows
import MoulinTables.Proof.Honest.Rate
import MoulinTables.Proof.Honest.May
import MoulinCores.Witness.Oracle
import Common.Threshold.Proof.MldsaDiagonal

/-! # Honest runs on messages sign -/
noncomputable section
namespace MoulinTables.Wire.Witness
open Clerk
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Valid commitment)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ε : ℝ}

theorem asOftenOnMessages : AsOftenOnMessages := fun p R ε C C' Q v H g key msg msg' E hp hw => by
  obtain ⟨μ, a, b, c⟩ := together (H := H) (Q := Q) hp hw msg msg'
  rw [← a, ← b, ← mean_ind, ← mean_ind, mean_map, mean_map]
  refine mean_congr _ fun x hx => ind_congr ⟨fun y => ?_, fun y => ?_⟩
  · obtain ⟨d, e, f⟩ := (c x hx).2 y.1
    exact ⟨(c x hx).1.1 y.1, by rw [d, e, f]; exact y.2⟩
  · obtain ⟨d, e, f⟩ := (c x hx).2 ((c x hx).1.2 y.1)
    exact ⟨(c x hx).1.2 y.1, by rw [← d, ← e, ← f]; exact y.2⟩
theorem signsOnMessages : SignsOnMessages := fun p R ε C C' Q v H g key msg msg' h hw r hr tame wide => by
  obtain ⟨u, hu, a, b⟩ := (together (H := H) (Q := Q) h.1 hw msg msg').right hr
  obtain ⟨d, e, f⟩ := b (a.2 ⟨tame, wide⟩)
  have := signsWhen p C C' Q v H key msg msg' h u hu
  simp only [Serves, ← d, ← e, ← f] at this
  exact this

theorem mapM_length {X σ ι α : Type} {Y : X → Type} {h : (x : X) → σ → PMF (Y x × σ)} (f : ι → Prog X Y α) (l : List ι) {s : σ} {r}
    (hr : r ∈ (lawWith h (l.mapM f) s).support) : r.1.length = l.length := by
  simpa using Honest.mapM_inv (h := h) (f := f) (Inv := fun d o _ => o.length = d.length) l [] [] (fun _ _ _ _ _ _ i _ _ => by simp [i]) rfl r hr
/-- Beyond the stock there are no sums and no nonces. -/
theorem beyond {H key G g} (hg : Honest.Possible key g) (v : Choices p) {r}
    (hr : r ∈ (lawWith (fun x => Honest.steered H key G g (.inr x)) (Honest.stockCalls C v) {}).support) :
    r.1.length = v.stock ∧ ∀ a, v.stock ≤ a → (r.2.nonces a).mask = 0 := by
  constructor
  · obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
    simpa using mapM_length _ _ hr
  · intro a ha
    refine keeps_only (P := fun x => (∀ κ l i, x ≠ .plus κ l i) ∧ ∀ n k, x = .nonce n k → n < v.stock) (φ := fun V : Vault p => (V.nonces a).mask)
      (fun x V hx r hr => ?_) ?_ _ r hr
    · have : r ∈ (Vault.answer key x V).support := by cases x <;> first | exact hr | exact hg _ _ hr | exact (hx.1 _ _ _ rfl).elim
      cases x <;> simp only [Vault.answer, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at this
      case plus => exact (hx.1 _ _ _ rfl).elim
      case nonce n k =>
        obtain ⟨_, -, _, -, _, -, rfl⟩ := this
        simp only [update_of_ne ((hx.2 n k rfl).trans_le ha).ne']
      all_goals
        repeat (first | obtain ⟨_, -, this⟩ := this)
        all_goals first | rfl | rw [this]
    · refine Honest.only_bind (Honest.only_forM (fun _ => Honest.only_call ⟨nofun, nofun⟩) _) fun _ =>
        Honest.only_bind (Honest.only_forM (fun _ => ?_) _) fun _ => ?_
      · exact Honest.only_bind (Honest.only_call ⟨nofun, nofun⟩) fun _ => trivial
      suffices s : ∀ l : List ℕ, (∀ n ∈ l, n < v.stock) → Only _ (l.mapM _) from s _ fun n => List.mem_range.1
      intro l hl
      induction l with
      | nil => rw [List.mapM_nil]; trivial
      | cons n l ih =>
        rw [List.mapM_cons]
        exact Honest.only_bind (Honest.only_bind (Honest.only_call ⟨nofun, fun _ _ e => by cases e; exact hl n (by simp)⟩) fun _ =>
          Honest.only_map _ (Honest.only_call ⟨nofun, nofun⟩)) fun _ => Honest.only_bind (ih fun m hm => hl m (by simp [hm])) fun _ => trivial
/-- **Some oracles meet `Wide` on all books.** -/
theorem wide_met (hR : R.Ok ε) (hC : C ⊆ C') (hf : #C' = p.f) : ∃ g : (z : Table R) → z.Val, ∀ B, Wide C C' g B := by
  refine ⟨fun | .hash (.lock _ _ j k) => if k = 1 then response (R := R) C' {} {} 0 (fun _ => 2 ^ 21) 0 j else 0 | .kitKeys _ => fun _ => ((0, 1), 0, 0)
              | .hash (.body ..) => 0 | .pads _ => 0 | .coinKeys _ => 0, fun _ _ v _ i _ hS => ?_⟩
  dsimp only
  rw [decode_congr (Z' := response (R := R) C' {} {} 0 (fun _ => 2 ^ 21) 0) fun j _ => by
    by_cases c : j ∈ C' <;> simp [Named.accept, Named.seeds, c, response_zero hR], decode_response hR hC hf hS, scale_zero, add_zero]
  exact le_trans (by decide +kernel) (natAbs_le_size _ 0)
theorem maySignOnMessages : MaySignOnMessages := fun p R ε C C' Q v H key msg msg' i h hw hp hr hT h2 hc hi => by
  obtain ⟨g, wide⟩ := wide_met hw.1 hw.2.1 hw.2.2.1
  obtain ⟨u, hu, ⟨G, d, V, hd, mem, en, st⟩, met⟩ :=
    maySign_at (verdict coinTail knownErrors) knownErrors shifts p C C' Q v H key msg msg' i h hp hr hT hw.2.2.2.2 h2 hc hi
  obtain ⟨len, out⟩ := beyond hd v mem
  have tame : Tame u.1.1.sums u.2 := fun a => by
    by_cases c : a < v.stock
    · have := Rate.size_offset 0
      rw [(st a c).1, (st a c).2, show (Honest.quiet key.1.2 0).1 + (Honest.calm key (v.cover a)).mask = -offset 0 by simp [Honest.quiet, Honest.calm], size_neg]
      omega
    · rw [en, out a (by omega), List.getD_eq_default _ _ (by simp only at len; omega)]
      simp [centred_zero, size_zero]
  obtain ⟨r, hr, a, b⟩ := joint_left (together (H := H) (g := g) (Q := Q) h.1 hw msg msg') hu
  obtain ⟨e, -, f⟩ := b ⟨tame, wide _⟩
  exact ⟨g, r, hr, a.1 ⟨tame, wide _⟩, by rw [e, f]; exact met⟩

theorem split_sums (hp : p.Ok) (hR : R.Ok ε) (hC : C ⊆ C') (hf : #C' = p.f) (m : Named R) (a : Name) : (m.split C' a).Sums C a := by
  have one {A V : Type} [CommRing A] [AddCommGroup V] (π : Points p.Party A) {s : A} (hs : π.Slot s) (pr : A →+ V) {S : Finset p.Party} (hS : #C' < #S) :
      ∑ j ∈ S \ C, pr (π.weight s S j * π.phi s C' (π.x j)) = pr 1 := by
    rw [← Points.phi_slot hs C', ← (Points.Shares.phi π s s S C').interpolate subset_rfl hS, map_sum]
    exact sum_subset sdiff_subset fun j hj n => by rw [π.phi_mem s (hC (by_contra fun c => n (mem_sdiff.2 ⟨hj, c⟩))), mul_zero, map_zero]
  obtain ⟨-, -, t₁, t₂⟩ := hp.sizes
  exact ⟨fun i => (one _ (hR.slots _).2.1 R.pr₁ (by rw [(hp.panels a).1]; omega)).trans hR.linear.2.1,
    fun i => (one _ (hR.slots _).2.2 R.pr₂ (by rw [(hp.panels a).2]; omega)).trans hR.linear.2.2.2⟩

theorem mem_aside {α : Type} {H : Bytes → Out} {g : (z : Table R) → z.Val} {c : With R Bytes (fun _ => Out) α} {a} (h : a ∈ (fixed (oracles H g) c).support) :
    a ∈ (fixed H (aside Table.law c)).support := by
  suffices s : ∀ T, MoulinCores.Witness.Extends g T → a ∈ (fixed H (Prod.fst <$> c.serve (keeps Table.law) T)).support from s _ fun _ _ e => by simp at e
  induction c with
  | ret b => exact fun _ _ => h
  | draw l k ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    exact fun T e => (PMF.mem_support_bind_iff ..).2 ⟨b, hb, ih b h T e⟩
  | ask z k ih =>
    intro T e
    rcases z with z | z
    · exact ih _ h T e
    · show a ∈ (fixed H (Prod.fst <$> (keeps Table.law (.inr z) T >>= fun r => (k r.1).serve (keeps Table.law) r.2))).support
      rw [keeps]
      cases x : T z with
      | some y => exact e z y x ▸ ih _ h T e
      | none =>
        refine (PMF.mem_support_bind_iff ..).2 ⟨g z, ?_, ih _ h _ e.update⟩
        rcases z with (_ | _) | (_ | _ | _) | _ | _ <;> exact PMF.mem_support_uniformOfFintype _

open MoulinTables.Witness (large small rows_ok answer answer_admitted) in
/-- **On both rows two lists sign on messages, beside random oracles and any corrupt set of at most `f` parties that follow the steps.** -/
theorem rows_sign : ∀ p ∈ [large, small], ∀ (R : Rings p) (ε : ℝ), R.Ok ε → ∀ (C C' S S' : Finset p.Party) (k : ℕ) (msg msg' : Bytes),
    C ⊆ C' → #C' = p.f → #S = p.T → #S' = p.T → 2 ≤ k → k ≤ 16 →
    ∃ v : Choices p, v.stock = k ∧ v.signers = S ∧ v.signers' = S' ∧ 0 < Pr (signsTwice C C' k R v msg msg') := by
  intro p hp R ε hR C C' S S' k msg msg' hC hf hS hS' k1 k2
  have ⟨ok, u, rk, hT₂⟩ : p.Ok ∧ p.preparers = univ ∧ p.rank = Moulin.ranked ∧ p.T₂ ≤ 25 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    exacts [⟨rows_ok.1, rfl, by rw [large, MoulinTables.Witness.row], by decide⟩,
      ⟨rows_ok.2.1, rfl, by rw [small, MoulinTables.Witness.row], by decide⟩]
  have := ok.sizes.2.2.2
  let v : Choices p := ⟨k, 11, S, S', [k], [], 0, 0, Named.split (R := R) C' {}, 0, fun _ => List.replicate (p.T₂ - 1) 0⟩
  let key : Key := (0, 0)
  have test : KeyTest 0 := by simp [KeyTest, gram, cross, MoulinCores.sideSquares, Negacyclic.mul, Negacyclic.elt]
  obtain ⟨g, r, hr, -, x, hx, x', hx', -, ⟨-, -, _, _, _, -, -, -, s, val⟩, -, -, _, _, _, -, -, -, s', val'⟩ :=
    maySignOnMessages p R _ C C' k v (fun _ => answer) key msg msg' 0
      ⟨ok, (card_le_card hC).trans hf.le, by simp [v, u, hS, hS'], by simp only [v]; omega, k2, le_rfl, by simp [v],
        fun a => ⟨split_sums ok hR hC hf _ a, by simp [v]; omega⟩, test⟩
      ⟨hR, hC, hf, fun a => ⟨fun _ => u ▸ subset_univ _, fun _ => u ▸ subset_univ _, rfl⟩, size_zero.trans_le (by norm_num)⟩ rk le_rfl hT₂
      (size_zero.trans_le (by norm_num)) (fun _ _ => answer_admitted.2) k1
  refine ⟨v, rfl, rfl, rfl, ENNReal.toReal_pos ((PMF.mem_support_iff ..).1 (MoulinCores.Witness.mem_law.2 ⟨fun _ => answer, ?_⟩)) (PMF.apply_ne_top _ _)⟩
  rw [signsTwice, fixed_bind, fixed_sample]
  refine (PMF.mem_support_bind_iff ..).2 ⟨key, ?_, ?_⟩
  · simp only [ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨0, PMF.mem_support_uniformOfFintype _, 0, Threshold.Witness.Diagonal.zero_key, rfl⟩
  · rw [fixed_bind]
    refine (PMF.mem_support_bind_iff ..).2 ⟨r, mem_aside hr, ?_⟩
    rw [show r.1.first = some x from hx, show r.1.second = some x' from hx', Option.bind_some, Option.bind_some, s, s']
    have ac {m σ} (h : Valid (fun _ => answer) key.pub.pk m σ) : fixed (fun _ => answer) (accepts call 55 key.pub.pk m σ : P Prop) = .pure True := by
      rw [fixed_accepts (f := fun _ => answer) fun _ => rfl, ← fixed_accepts (g := fun _ => answer) (h := fun _ => pure answer) fun _ => rfl, h]; rfl
    dsimp only
    rw [fixed_bind, ac (m := msg) val, PMF.pure_bind, fixed_bind, ac (m := msg') val', PMF.pure_bind, fixed_pure]
    simp

end MoulinTables.Wire.Witness
