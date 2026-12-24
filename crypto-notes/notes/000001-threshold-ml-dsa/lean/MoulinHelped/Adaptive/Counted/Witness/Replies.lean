import MoulinHelped.Adaptive.Counted.Witness.Late
import MoulinHelped.Adaptive.Counted.Witness.Prep
import MoulinHelped.Adaptive.Counted.Witness.Writes
import MoulinHelped.Adaptive.Witness.Tie.Online
import MoulinHelped.Adaptive.Witness.Tie.Packed
/-! # True replies in a key generation are tidy -/
noncomputable section
open MoulinMajority
set_option exponentiation.threshold 600
namespace MoulinHelped.Adaptive.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common Cost
open Cost.Data (code)
open Front
open MoulinHelped.Witness (honest servedLog lq keyQ batchQ nextBody NoWave)
open MoulinHelped.Witness.Short (Early Late)
variable {G : Setup} {C : Finset (Party G)}

section
variable {O O' Q Q' β β' : Type} {R : Q → Type} {R' : Q' → Type} {t : Task G} {ok : O' → Prop} {pre : Q' → Prop} {ans : ∀ x, R' x → Prop} {post : β' → Prop}
  {d : O' → O} {q : Q → Q'} {r : ∀ x, R' (q x) → R x} {f : β → β'}
theorem fine_after : ∀ (l) {p : MoulinHelped.PartySteps (G.static C) O Q R β}, Fine t ok pre ans post (p.up d q r f) → Fine t ok pre ans post ((p.after l).up d q r f)
  | y :: l, .send _ _, h => fine_after l (h.2.2 y.1.up y.2)
  | [], .send .., h | [], .done _, h | [], .fail, h | [], .ask .., h | _ :: _, .done _, h | _ :: _, .fail, h | _ :: _, .ask .., h => h
end
theorem fine_served {β β' : Type} {t : Task G} {N B} {post : β' → Prop} {f : β → β'} (g) : ∀ {p : MoulinHelped.PostCommit (G.static C) β},
    FinePost t N B post (upPost f p) → FinePost t N B post (upPost f (servedLog g p).2)
  | .ask (.matrix x) k, h => fine_served g (p := k _) (h.2 (g (.a x)) trivial)
  | .ask (.weights x y) k, h => fine_served g (p := k _) (h.2 (g (.tie x y)) trivial)
  | .ask (.store ..) k, h | .ask (.report _) k, h => fine_served g (p := k _) (h.2 () trivial)
  | .ask (.spend ..) _, h | .ask (.offsets ..) _, h | .done _, h | .fail, h | .send .., h => h
theorem fine_lq {t' : Task G} {N B post} {f : _ → Option ReadyBatch} (g t S own) {q₀ : Party G → MoulinHelped.PostCommit (G.static C) _}
    (h : ∀ j, FinePost t' N B post (upPost f (q₀ j))) : ∀ n j, FinePost t' N B post (upPost f (lq g t S own q₀ n j))
  | 0, j => fine_served g (h j)
  | n + 1, j => by
    have := fine_lq g t S own h n j
    simp only [lq, MoulinHelped.Witness.lateAt] at this ⊢
    split
    · rename_i k e; rw [e] at this; exact fine_served g ((show ∀ r l, FinePost t' N B post (upPost f (k r l)) from fun r => this.2.2 r.up) _ _)
    · exact this

/-- The move is the act of a tidy call with empty strings. -/
def Can (x : Move G) : Prop := ∃ z : Call G, z.Tidy 2 ∧ (¬ z.isOra ∧ ∀ j, z ≠ .fall j) ∧ z.act = .move x
theorem short_codeword (f) {x : Vals} (h : Short x) (e) : Short (MoulinHelped.codeword f x e) := by
  unfold MoulinHelped.codeword curve
  exact .sum fun k _ => .smul _ fun g hg => h _ (hg.trans ((Nat.le_mul_of_pos_left g f.succ_pos).trans (Nat.le_add_right ..)))
theorem said_empty {t : Task G} (h : (participants t).length ≤ 256) : Said t (.sent {}) := said_plain h past_zero past_zero past_zero fun _ _ => rfl
theorem calls_of : ∀ {xs : List (Move G)}, (∀ x ∈ xs, Can x) →
    ∃ zs : List (Call G), zs.map Call.act = xs.map .move ∧ ∀ z ∈ zs, z.Tidy 2 ∧ ¬ z.isOra ∧ ∀ j, z ≠ .fall j
  | [], _ => ⟨[], rfl, nofun⟩
  | x :: _, h => by
    obtain ⟨z, a, b, c⟩ := h x List.mem_cons_self
    obtain ⟨zs, e, f⟩ := calls_of fun u hu => h u (List.mem_cons_of_mem _ hu)
    exact ⟨z :: zs, congrArg₂ _ c e, List.forall_mem_cons.2 ⟨⟨a, b⟩, f⟩⟩

theorem outs_single {o : MoulinHelped.OutputShares} (h : Outs (upShares o)) {x : MoulinHelped.Output} (hx : x.up ∈ outputs) {v : Vals} (hv : Short v) :
    Outs (upShares (o + Pi.single x v)) := fun y => by
  have u := h y
  simp only [upShares, Pi.add_apply, Pi.single_apply] at u ⊢
  refine ⟨u.1.add (.ite hv past_zero), fun m => ?_⟩
  rw [u.2 m, if_neg, add_zero]
  exact fun e => m (by rwa [← output_up_down y, e])
variable {t : MoulinHelped.Task (G.static ∅)} (hn : G.n ≤ 256)
include hn
theorem view_written (t' : Task G) (y) (v : Party G → ℕ ⊕ ℕ) {spread b a} (hy : y = honest t spread b { nonces := v, audited := a }) (ha : a ⊆ range 64)
    (hb : ∀ j, Said t' (.sent (b j).up)) (hv : ∀ j, (v j).elim (· < 2 ^ 256) (· < 2 ^ 512)) (j) :
    ∃ (c : Cast G) (o : Direct G), (c.Tidy 2 ∧ o.Tidy) ∧ c.read = y.broadcast.up ∧ o.read = (y.priv j).up := by
  subst hy
  set y := honest t spread b { nonces := v, audited := a }
  have w := writes G univ ((card_fin _).le.trans hn)
  obtain ⟨c, hc, -, -, e⟩ := w.1 2 y.broadcast.up [] (.sum fun j _ => (hb j).2.1.1) past_zero
    (fun j => ⟨.ite ((hb j).2.2.1 j).1 past_zero, fun h => absurd (mem_univ j) h⟩) (fun j => ⟨fun h => absurd (mem_univ j) h, hv j⟩)
    ha ⟨Nat.zero_le _, nofun⟩ (show (code ([] : Bytes)).size ≤ 2 by decide) rfl (by decide)
  obtain ⟨o, ho, e'⟩ := w.2.1 (y.priv j).up (fun j h => absurd (mem_univ j) h)
    (fun k i => ⟨.ite (short_codeword _ (hb i).2.1.2.1 _) (((hb i).2.2.1 j).2 k), fun h => absurd (mem_univ i) h⟩) (subset_univ _)
  exact ⟨c, o, ⟨hc, ho⟩, e fun _ _ => rfl, e'⟩
variable (hG : G.Fit) (ht : t.up.Ok)
include hG ht
omit hn in
theorem fine_early (i l) : FinePre t.up Result (upPre (·.up) (MoulinHelped.Witness.after t i l)) :=
  fine_after _ (by rw [← upPre, up_party, ← up_plan]; exact fine_prep hG ht i)
omit hn in
theorem outs_padded {i l κ} (h : MoulinHelped.Witness.after t i l = .done κ) (j) (o : MoulinHelped.PartyState (G.static ∅)) (s) :
    Outs (upShares (κ.out j o + Pi.single .pad (MoulinHelped.padOver j s o.streams .online))) := by
  have k : Result κ.up := by have := fine_early hG ht i l; rwa [h] at this
  exact outs_single (by simpa only [MoulinHelped.PrepResult.up, state_down_up] using k j o.up) (by simp [outputs, MoulinHelped.Output.up])
    (short_padOver j _ o.up.streams .online)
theorem early_written (T δ) {r n} (hr : r n = { nonces := (r n).nonces, audited := (r n).audited }) (ha : (r n).audited ⊆ range 64)
    (hv : ∀ j, ((r n).nonces j).elim (· < 2 ^ 256) (· < 2 ^ 512)) (j) : let y := MoulinHelped.Witness.V t T δ r n
    ∃ (c : Cast G) (o : Direct G), (c.Tidy 2 ∧ o.Tidy) ∧ c.read = y.broadcast.up ∧ o.read = (y.priv j).up :=
  view_written hn t.up _ (r n).nonces (congrArg (honest t false _) hr) ha (fun i => by
    have := fine_early hG ht i (MoulinHelped.Witness.L t T δ r n)
    unfold nextBody; split
    · rename_i e; rw [e] at this
      simpa only [MoulinHelped.Outgoing.up, state_down_up] using this.1 (MoulinHelped.Witness.own' t T δ i).up trivial
    · exact said_empty (participants_le hG ht)) hv j
theorem late_written (g S) {own q} (outs : ∀ j, Outs (upShares (own j))) (hq : ∃ D, q = keyQ t D ∨ ∃ key told, q = batchQ t key D told) (n j) :
    let y := MoulinHelped.Witness.lateView t S own (lq g t S own q n)
    ∃ (c : Cast G) (o : Direct G), (c.Tidy 2 ∧ o.Tidy) ∧ c.read = y.broadcast.up ∧ o.read = (y.priv j).up := by
  have s := participants_le hG ht
  have fine (j) : FinePost t.up 1 0 (fun _ => True) (upPost (Option.map (·.up)) (q j)) := by
    obtain ⟨D, rfl | ⟨key, told, rfl⟩⟩ := hq
    · rw [keyQ, upPost, steps_map (k' := fun _ => none) (up_keygenFinish t j _ 0 0) fun _ => rfl]
      exact (fine_keygenFinish s j _ one_pos one_pos).map fun _ _ => trivial
    · rw [batchQ, upPost, steps_map (f := Option.map (·.up)) (k := some) (k' := some) (up_openMaskedKey t j ..) fun _ => rfl]
      exact (fine_openMaskedKey s j ..).map fun _ _ => trivial
  exact view_written hn t.up _ (fun _ => .inr 0) rfl (empty_subset _) (fun i => by
    have := fine_lq g t S own fine n i
    split
    · rename_i e; rw [e] at this; simpa only [MoulinHelped.Outgoing.up, shares_down_up] using this.1 _ (outs i)
    · exact said_empty s) (fun _ => Nat.two_pow_pos _) j
theorem can_early (T δ) {r c} (hr : ∀ n, r n = { nonces := (r n).nonces }) (hv : ∀ n j, ((r n).nonces j).elim (· < 2 ^ 256) (· < 2 ^ 512))
    (hc : ∀ j, c j < 2 ^ 256) : Early t T δ r (fun x => NoWave x ∧ Can x.up) c := fun n j => by
  obtain ⟨u, o, ⟨hu, ho⟩, e, e'⟩ := early_written hn hG ht T δ (by rw [hr n]) (by rw [hr n]; exact empty_subset _) (hv n) j
  exact ⟨fun _ _ _ => ⟨nofun, nofun⟩, .reply _ u o [], ⟨hc j, hu, ho, Nat.zero_le _⟩, ⟨nofun, fun _ => nofun⟩, by rw [Call.act, e, e']; rfl⟩
theorem can_late (g S D) {own d} (outs : ∀ j, Outs (upShares (own j))) (hd : ∀ j, d j < 2 ^ 256) :
    Late g t S own (keyQ t D) (fun x => NoWave x ∧ Can x.up) d := fun n j => by
  obtain ⟨c, p, ⟨hc, hp⟩, e, e'⟩ := late_written hn hG ht g S outs ⟨D, .inl rfl⟩ n j
  exact ⟨fun _ _ _ => ⟨nofun, nofun⟩, .next _ c p [], ⟨hd j, hc, hp, Nat.zero_le _⟩, ⟨nofun, fun _ => nofun⟩, by rw [Call.act, e, e']; rfl⟩
omit hn hG ht in
theorem can_start (j : Party G) : NoWave (.start j (.keygen 0 : MoulinHelped.Task (G.static ∅))) ∧ Can (MoulinHelped.Move.start (G := G.static ∅) j (.keygen 0)).up :=
  ⟨fun _ _ _ => ⟨nofun, nofun⟩, .start j (.keygen 0) [], ⟨⟨show (code (0, 0)).size ≤ _ by decide, trivial⟩, Nat.zero_le _⟩, ⟨nofun, fun _ => nofun⟩, rfl⟩
end MoulinHelped.Adaptive.Counted.Witness
