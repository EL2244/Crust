import ExactSeeds.SlotSpecified.Proof.CoreStep
/-! # Many keys: whole runs, with all keys true and with one key planted -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof.Many
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call User Hash)
open Joined.Proof (coupled_of_left coupled_until)
open Joined.Proof.Keys (Desk Tape Upper Kept SameKeys namedOn desk₀ bind_one result_cases coupled_support)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {P : SeedEngine.Setup.Setting} {B : Type} {RB : B → Type}
  {F : Family Z} {rho : Rho} {O : Single Z rho} {s₀ : Pair} {M : Mirrors F O s₀} {k : ℕ} {C : Finset G.H} {φ : Type}
  (Φ : Filter Z P RB φ)

theorem next_parties {m m' : S.Memory} {f : φ} {up : Upper S} {z : Ground F} {z' : Field F O} (n : Near M k (stored rho s₀ m) z z')
    (salts : m'.salts = m.salts) (runs : m'.runs = m.runs) (same : SameKeys z.1.1.2[k]? m m') (kept : Kept m z.1.1) (x : Act Z P B) :
    Coupled (Next M k m m' z) 1 0 (lawWith (midL F rho s₀ k Φ) (atop RB C x (m, ())) (f, up, z))
      (lawWith (midR F O s₀ k Φ) (atop RB C x (m', ())) (f, up, z')) := by
  cases x with
  | setup c => exact next_call Φ n (.inl c) (.inl rfl) fun _ => ⟨rfl, salts, runs, rfl, rfl⟩
  | admit i y => exact next_call Φ n (.inr (.admit _ y)) (.inl rfl) fun _ => ⟨rfl, salts, runs, rfl, rfl⟩
  | hash y => exact next_call Φ n (.inr (.hash y)) (.inl rfl) fun _ => ⟨rfl, salts, runs, rfl, rfl⟩
  | draw i y => exact next_call Φ n (.inr (.draw _ y)) (.inr (.inl ⟨_, _, rfl⟩)) fun a => by cases a <;> simp [salts, runs]
  | start i x =>
    exact next_call Φ n (.inr (.run (.start _ x ()))) (.inr (.inr ⟨_, _, rfl⟩)) fun a => by
      rcases a with _ | ⟨_, _⟩ <;> simp [salts, runs]
  | clock i j y =>
    simp only [atop, parties, runs]
    cases (m.runs i)[j]? with
    | none => exact next_pure Φ n ⟨salts, runs, rfl, rfl⟩
    | some v => exact next_call Φ n (.inr (.clock _ v.1 y)) (.inl rfl) fun _ => ⟨rfl, salts, runs, rfl, rfl⟩
  | join i j y =>
    simp only [atop, parties, host, runs]
    split
    · exact next_call Φ n (.inr (.run (.join ..))) (.inl rfl) fun a => by cases a <;> simp [salts, runs]
    · exact next_pure Φ n ⟨salts, runs, rfl, rfl⟩
  | round i j e =>
    simp only [atop, parties, host, runs]
    split
    · exact next_call Φ n (.inr (.run (.reply ..))) (.inl rfl) fun a => by cases a <;> simp [salts, runs]
    · exact next_pure Φ n ⟨salts, runs, rfl, rfl⟩
  | verdict i j y =>
    simp only [atop, parties, host, runs]
    split
    swap
    · exact next_pure Φ n ⟨salts, runs, rfl, rfl⟩
    rename_i run rid here
    rw [lawWith_call_seq, lawWith_call_seq]
    refine bind_one (near_mid Φ n f up (c := .inr (.run (.verdict (S.holder i) run y))) (.inl rfl)) ?_
    rintro ⟨_, f₁, u₁, z₁⟩ ⟨_, f₂, u₂, z₂⟩ ⟨g, b | ⟨-, e₀, e, n₁⟩⟩
    · exact coupled_of_left _ fun a ha _ => .inl (lawWith_inv (Inv := fun u => Spoilt k u.2.2) (mid_stays Φ _) _ b a ha)
    obtain rfl : f₁ = f₂ := e₀
    obtain rfl : u₁ = u₂ := e
    simp only [lawWith_call_seq, midL, midR, left_result, right_result, PMF.pure_bind]
    have n₂ : Near M k (stored rho s₀ m) (z₁.1, z₁.2.1, z₁.2.2 ∨ Hit F z₁.2.1 z₁.1.1.1.2 z₁.1.1.1.2) z₂ :=
      ⟨n₁.tape, n₁.twin, n₁.worlds, n₁.seat⟩
    obtain ⟨e, e'⟩ | ⟨o, o', e, e', h, h'⟩ := result_cases n₁.twin (S.holder i) run <;> rw [e, e']
    · exact .pure (.inr ⟨rfl, g, salts, rfl, rfl, rfl, n₂, .inl ⟨rfl, rfl⟩⟩)
    · refine .pure (.inr ⟨rfl, g, salts, rfl, rfl, rfl, n₂, .inr ⟨i, run, rid, o, o', ?_, h, h', rfl, rfl⟩⟩)
      simp only [update_self]
      exact List.mem_of_getElem? (i := j) (by simp [here])
  | under kid x =>
    simp only [atop, parties, taken_iff same]
    split
    swap
    · exact next_pure Φ n ⟨salts, runs, rfl, rfl⟩
    simp only [lawWith_map, lawWith_call, PMF.map_comp]
    refine Coupled.map ((next_under Φ n same kept kid x ‹_›).mono ?_ le_rfl le_rfl)
    rintro r r' ⟨e, e₀, e', d, n⟩
    exact .inr ⟨congrArg some e, d ▸ .refl _, salts, runs, e₀.symm, e'.symm, n, .inl ⟨rfl, rfl⟩⟩

theorem left_stays (o) (x : Act Z P B) (u : Left φ F) (b : Spoilt k u.2.2.2) :
    ∀ r ∈ (left Φ C F o k x u).support, Spoilt k r.2.2.2.2 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact lawWith_inv (Inv := fun u => Spoilt k u.2.2) (mid_stays Φ _) _ b y hy

variable (M k) in
theorem runs_beside (f : φ) (first : Good F ∅ (Left.start F f)) (stays : ∀ (x : Act Z P B) (u : Left φ F) N, Good F N u →
    ∀ r ∈ (left Φ C F (some (rho, s₀)) k x u).support, Good F (N ∪ (Act.taken x r.1).toFinset) r.2) {α : Type}
    (A : Prog (Act Z P B) (Act.Ans RB) α) :
    Coupled (fun r r' => Spoilt k r.2.2.2.2 ∨ (r.1 = r'.1 ∧ Both M k r.2 r'.2)) 1 0
      (lawWith (left Φ C F (some (rho, s₀)) k) A (Left.start F f))
      (lawWith (right Φ C F O (image (S.K.expandA rho) s₀) k) A (Right.start F O f)) := by
  refine coupled_until (Bad := fun u : Left φ F => Spoilt k u.2.2.2) (fun x u v b _ => ?_) (left_stays Φ _) A
    ⟨⟨_, first⟩, rfl, rfl, fun _ _ => ⟨.rfl, fun _ => rfl⟩, rfl, rfl, rfl,
      ⟨rfl, rfl, fun _ => rfl, fun _ _ => .inl rfl, fun _ _ => rfl, fun _ h => by simp [Left.start, desk₀] at h⟩,
      fun _ _ => rfl, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨⟨m, _⟩, f, up, z⟩ := u
  obtain ⟨⟨m', _⟩, f', up', z'⟩ := v
  obtain rfl : f' = f := b.front
  obtain rfl : up' = up := b.upper
  obtain ⟨N, g⟩ := b.good
  have c : Coupled (fun r r' => Spoilt k r.2.2.2.2 ∨ (r.1 = r'.1 ∧ Moved M k m m' z.1 r.2 r'.2)) 1 0
      (left Φ C F (some (rho, s₀)) k x ((m, ()), f', up', z))
      (right Φ C F O (image (S.K.expandA rho) s₀) k x ((m', ()), f', up', z')) :=
    Coupled.map (next_parties Φ b.near b.salts b.runs b.keys g.2 x)
  exact (coupled_support c (stays x _ N g)).mono (fun r r' ⟨g', h⟩ => h.imp id fun ⟨e, y⟩ => ⟨e, y.both b.keys ⟨_, g'⟩⟩) le_rfl le_rfl

/-- A win on the planted key is a win in the single game. -/
theorem won_single {r : (S.Kid × Bytes × Sig) × Left φ F} {v : Right φ F O} (b : Both M k r.2 v) (w : Won C F r)
    (p : r.2.2.2.2.1.1.2[k]? = some r.1.1.1) : O.wins v.2.2.2.2.2 r.1.2.1 r.1.2.2 := by
  obtain ⟨⟨⟨rid, r', t⟩, msg, σ⟩, u⟩ := r
  obtain ⟨⟨i, -, hi⟩, w⟩ := w
  obtain ⟨N, -, kept⟩ := b.good
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 hi
  obtain ⟨y, κ, hy, hκ, e, -⟩ := kept.keys i _ q hq
  obtain rfl := Option.some.inj (hκ.symm.trans (b.near.twin.plant _ p).1)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨no, -⟩ | ⟨rid', p', mt⟩ := b.near.seat
  · exact absurd (no.symm.trans p) (by simp)
  obtain rfl : rid' = rid := Option.some.inj (p'.symm.trans p)
  rw [show namedOn u.2.2.2.1.1 rid' = some y from hy] at mt
  refine M.wins _ _ _ _ _ _ _ _ mt (fun j hj => ?_) w
  obtain ⟨q', hq'⟩ := Option.ne_none_iff_exists'.1 hj
  obtain ⟨y', κ', hy', hκ', -, rfl⟩ := kept.keys j _ q' hq'
  obtain rfl := Option.some.inj (hκ'.symm.trans hκ)
  obtain rfl := Option.some.inj (hy'.symm.trans hy)
  exact congrArg (·.getD 0) hq'
/-- The run of a stored key is not spoiled, and its name is among those whose seed was drawn. -/
theorem won_drawn {N} {r : (S.Kid × Bytes × Sig) × Left φ F} (g : Good F N r.2) (w : Won C F r) :
    (∀ R, r.2.2.2.2.1.1.1.1.records r.1.1.1 = some R → ¬ R.spoiled) ∧ ∃ j < #N, r.2.2.2.2.1.1.2[j]? = some r.1.1.1 := by
  obtain ⟨⟨i, -, hi⟩, -⟩ := w
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 hi
  obtain ⟨y, κ, hy, hκ, -⟩ := g.2.keys i _ q hq
  obtain ⟨z, hz, -⟩ := Option.map_eq_some_iff.1 hy
  obtain ⟨R, hR, hf⟩ := Option.bind_eq_some_iff.1 hz
  have clean (R') (h : r.2.2.2.2.1.1.1.1.records r.1.1.1 = some R') : ¬ R'.spoiled := fun s => by
    obtain rfl := Option.some.inj (h.symm.trans hR)
    simp [((g.1.records _ _ hR).2.2.2.1 s).1] at hf
  refine ⟨clean, ?_⟩
  obtain mem | ⟨R', h, s⟩ := g.1.order.2.2 r.1.1.1 (by simp [hκ])
  swap
  · exact absurd s (clean _ h)
  obtain ⟨j, hj⟩ := List.getElem?_of_mem mem
  refine ⟨j, (List.getElem?_eq_some_iff.1 hj).1.trans_le ?_, hj⟩
  rw [← List.toFinset_card_of_nodup g.1.order.1]
  have ex (a) (ha : a ∈ r.2.2.2.2.1.1.2.toFinset) := Option.ne_none_iff_exists'.1 (g.1.order.2.1 a (List.mem_toFinset.1 ha)).2
  refine card_le_card_of_injOn (fun a => ((r.2.2.2.2.1.1.1.1.records a).getD R).x) (fun a ha => ?_) fun a ha b hb e => ?_
  · obtain ⟨A, hA⟩ := ex a ha
    simpa [hA] using (g.1.records _ _ hA).1
  · obtain ⟨A, hA⟩ := ex a ha
    obtain ⟨B, hB⟩ := ex b hb
    simp only [hA, hB, Option.getD_some] at e
    exact Option.some.inj ((g.1.records _ _ hA).2.1.symm.trans (e ▸ (g.1.records _ _ hB).2.1))
end ExactSeeds.SlotBatch.Joined.Specified.Proof.Many
