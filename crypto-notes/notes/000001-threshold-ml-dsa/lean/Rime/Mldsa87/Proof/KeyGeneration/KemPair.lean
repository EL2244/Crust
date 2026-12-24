import Rime.Mldsa87.Proof.KeyGeneration.KemClosed
import Rime.Mldsa87.Proof.KeyGeneration.KemFresh
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Keygen.Kem
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β : Type} (ld : Party G)
def encDraw (real : Bool) : Enc T := fun k _ _ => .draw (unif (Key × Key)) fun m =>
  .ret ((G.W.kem.enc k m.1).1, if real then (G.W.kem.enc k m.1).2 else m.2)
theorem Cpl.spare {γ : Type} {a : α} (p : PMF γ) {f : γ → PMF β} {Rel : α → β → Prop} (h : ∀ c, Cpl (.pure a) (f c) Rel) :
    Cpl (.pure a) (p.bind f) Rel := by
  have := Cpl.same p (f := fun _ => PMF.pure a) h; rwa [PMF.bind_const] at this
theorem off_update {S : Ora T ⊕ Cell G → Prop} {U U' : Tab (Below T)} {i : DecidableEq _} (o : Off S U U') {z} (c : S z) (v) :
    Off S (@update _ _ i U z v) U' ∧ Off S U (@update _ _ i U' z v) :=
  ⟨fun y n => (Moment.upd_ne fun e : y = z => n (e ▸ c)).trans (o y n), fun y n => (o y n).trans (Moment.upd_ne fun e : y = z => n (e ▸ c)).symm⟩
theorem swap_real : Swaps (T := T) (encCell 3) (encDraw true) := fun k a j U U' h _ _ _ o => by
  change Cpl (lazyT _ (.ask _ _) _) (PMF.bind _ _) _
  rw [lazyT_ask_none _ h, unif_pair, PMF.bind_bind]
  refine .same _ fun m => ?_
  rw [PMF.bind_map]
  exact .spare _ fun _ => .pure ⟨rfl, (off_update (i := fun _ _ => propDecidable _) o (z := .inr (.enc a j)) trivial _).1, fun z c _ => ⟨by exact Moment.upd_ne (i := fun _ _ => propDecidable _) c, rfl⟩⟩
theorem swap_ideal : Swaps (T := T) (encDraw false) (encCell 4) := fun k a j U U' _ _ h h' o => by
  change Cpl (PMF.bind _ _) (lazyT _ (.ask _ _) _) _
  rw [lazyT_ask_none _ h, unif_pair, PMF.bind_bind]
  refine .same _ fun m => ?_
  change Cpl _ (lazyT _ (.ask _ _) _) _
  rw [PMF.bind_map, lazyT_ask_none _ ((Moment.upd_ne (by simp)).trans h')]
  exact .same _ fun u => .pure ⟨rfl, (off_update (i := fun _ _ => propDecidable _) (off_update (i := fun _ _ => propDecidable _) o (z := .inr (.enc a j)) trivial _).2 (z := .inr (.key a j)) trivial _).2,
    fun z c c' => ⟨rfl, by exact (Moment.upd_ne (i := fun _ _ => propDecidable _) c').trans (Moment.upd_ne (i := fun _ _ => propDecidable _) c)⟩⟩
abbrev Ring (G : Setting) := (Fin G.W.qRun → Dig) × List (Fin G.W.qRun × G.W.kem.CT) × List (Fin G.W.qRun)
def table (ι Y : Type) [Fintype ι] [Fintype Y] [Nonempty Y] : PMF (ι → Y) := unif (ι → Y)
def pairHost {ι : Type} (K : Kem) (c : ℕ) (real : Bool) : (x : Pairing K ι) → (ι → Dig) × List (ι × K.CT) × List ι →
    Closed (x.Reply K × (ι → Dig) × List (ι × K.CT) × List ι)
  | .key i, s => pure ((K.gen (s.1 i)).1, s)
  | .enc i, s => if s.2.1.length < c ∧ i ∉ s.2.2 then .draw (unif (Key × Key)) fun m => let y := K.enc (K.gen (s.1 i)).1 m.1
      .ret (some (y.1, if real then y.2 else m.2), s.1, (i, y.1) :: s.2.1, s.2.2) else pure (none, s)
  | .dec i ct, s => pure (if (i, ct) ∈ s.2.1 then none else some (K.dec (K.gen (s.1 i)).2 ct), s.1, s.2.1, i :: s.2.2)
theorem pairing_eq {ι : Type} [Fintype ι] (K : Kem) (c : ℕ) (real : Bool) : pairing ι K c (fun _ => real) =
    .on (Z := Empty) (V := Nothing) (fun e => e.elim) ((fun x => ((), x, [], [])) <$> sample (table ι Dig)) (pairHost K c real)
      fun b _ => pure b := by
  unfold pairing; congr 1
theorem mix_table {Z Y ι : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) [Fintype ι] [Fintype Y] [Nonempty Y] (idx : Z → Option ι)
    (N : Y → (z : Z) → V z → V z) (inj : ∀ z z' i, idx z = some i → idx z' = some i → z = z')
    (law : ∀ z i, idx z = some i → ((unif Y).bind fun y => (ν z).map (N y z)) = ν z) (p : Prog Z V α) :
    ((table ι Y).bind fun x => lazy ν (p.via fun z => (fun v => (idx z).elim v fun i => N (x i) z v) <$> call z) fun _ => none) =
      lazy ν p fun _ => none := mix ν idx N inj law p
def kemAt : Ora T ⊕ Cell G → Option (Fin G.W.qRun) | .inr (.kem m) => if h : m < G.W.qRun then some ⟨m, h⟩ else none | _ => none
def kemPut (y : Dig) : (z : Ora T ⊕ Cell G) → Below T z → Below T z | .inr (.kem _), _ => y | _, v => v
def kemMix (x : Fin G.W.qRun → Dig) (z : Ora T ⊕ Cell G) (v : Below T z) : Below T z := (kemAt z).elim v fun i => kemPut (x i) z v
def withKem (g : Whole T) (x : Fin G.W.qRun → Dig) : Whole T := fun z => kemMix x z (g z)
theorem withKem_lt (g : Whole T) (x) {m : ℕ} (h : m < G.W.qRun) : withKem g x (.inr (.kem m)) = x ⟨m, h⟩ := by simp [withKem, kemMix, kemAt, h, kemPut]
theorem withKem_ge (g : Whole T) (x) {m : ℕ} (h : ¬ m < G.W.qRun) : withKem g x (.inr (.kem m)) = g (.inr (.kem m)) := by simp [withKem, kemMix, kemAt, h]
theorem near_kem (g : Whole T) (x) (s : Box' T) : Near' (byTable g) (byTable (withKem g x)) 3 3 s :=
  ⟨fun _ => rfl, fun c h => by cases c <;> first | rfl | exact (h trivial).elim, fun _ _ _ => rfl, le_rfl, fun _ _ _ => .rfl⟩
theorem kem_mix (p : Low T Bool) : ((table _ Dig).bind fun x => lazy (lawBelow T) (p.via fun z => kemMix x z <$> call z) fun _ => none) =
    lazy (lawBelow T) p fun _ => none := by
  refine mix_table _ kemAt kemPut (fun z z' i h h' => ?_) (fun z i h => ?_) p
  · have f {z : Ora T ⊕ Cell G} (h : kemAt z = some i) : z = .inr (.kem i) := by
      unfold kemAt at h; split at h
      · split_ifs at h; cases h; rfl
      · cases h
    rw [f h, f h']
  · unfold kemAt at h; split at h
    · change ((unif Dig).bind fun y => (unif Dig).map fun _ => y) = unif Dig
      exact (congrArg _ (funext fun y => PMF.map_const _ y)).trans (PMF.bind_pure _)
    · cases h
structure Tracks (s : Box' T) (t : Ring G) : Prop where
  (made : ∀ m, (s.made m).isSome → m < G.W.qRun) (inj : ∀ ms ∈ s.star, ∀ a b, Honest a → Honest b → ms a = ms b → a = b)
  (chal : ∀ y ∈ t.2.1, ∃ ms ∈ s.star, ∃ a j, Honest a ∧ Honest j ∧ ms j = y.1 ∧ (s.sent a j).map (·.1) = some y.2)
  (len : t.2.1.length ≤ (Finset.univ.filter fun p : Party G × Party G => (s.sent p.1 p.2).isSome).card)
  (used : ∀ i ∈ t.2.2, (↑i ∈ s.past ∧ ∀ ms ∈ s.star, ∀ a, Honest a → ms a ≠ i) ∨ ∃ ms ∈ s.star, ∃ j ∈ s.taken, Honest j ∧ ms j = i)
theorem Tracks.keep {s s' : Box' T} {t : Ring G} (h : Tracks s t) (sent : s'.sent = s.sent) (taken : s.taken ⊆ s'.taken) (star : s'.star = s.star)
    (past : s.past ⊆ s'.past) (made : ∀ m, (s'.made m).isSome → (s.made m).isSome ∨ m < G.W.qRun) : Tracks s' t :=
  ⟨fun m e => (made m e).elim (h.made m) id, star ▸ h.inj, star ▸ sent ▸ h.chal, sent ▸ h.len, fun i e => star ▸ (h.used i e).imp
    (fun u => ⟨past u.1, u.2⟩) fun ⟨ms, a, j, b, c⟩ => ⟨ms, a, j, taken b, c⟩⟩
theorem Tracks.step {s s' : Box' T} {t : Ring G} {x : Op T} (h : s.lost ∨ Tracks s t) (u : Stepped ld 3 s x s')
    (n : ∀ a j W y, x ≠ .send a j W y) : s'.lost ∨ Tracks s' t := by
  rcases u with rfl | ⟨l, -, rfl | u⟩
  · exact h
  · exact .inl rfl
  have h := h.resolve_left l
  right
  cases x
  case send => exact (n _ _ _ _ rfl).elim
  case take => exact h.keep u.1.sent (u.2 ▸ List.subset_cons_self ..) u.1.star u.1.past u.1.made
  case star ms =>
    obtain ⟨rfl, e, u⟩ := u
    refine ⟨h.made, fun _ c a b ha hb q => ?_, fun y c => ?_, h.len, fun i c => .inl ?_⟩
    · cases c; have := (u a ha).2; rw [q, (u b hb).2] at this; exact (Option.some.inj this).symm
    · obtain ⟨_, c, -⟩ := h.chal y c; rw [e] at c; cases c
    · rcases h.used i c with v | ⟨_, c, -⟩
      · exact ⟨v.1, fun _ c a ha q => by cases c; exact (u a ha).1 (q ▸ v.1)⟩
      · rw [e] at c; cases c
  case deal => exact h.keep u.1.sent (u.1.taken ▸ fun _ => id) u.1.star u.1.past u.1.made
  case tries => obtain ⟨-, r, rfl⟩ := u; exact h.keep rfl (fun _ => id) rfl (fun _ => id) fun _ => .inl
  all_goals exact h.keep u.sent (u.taken ▸ fun _ => id) u.star u.past u.made
theorem starAt_some {s : Box' T} {a : Party G} {m : ℕ} (h : starAt s a = some m) :
    Honest a ∧ (s.made m).isSome ∧ ∃ ms ∈ s.star, ms a = m := by
  unfold starAt at h; split_ifs at h with c
  simp only [Option.filter_eq_some_iff, Option.map_eq_some_iff] at h
  exact ⟨c, h.2, h.1⟩
end Rime.Mldsa87.Keygen.Kem
