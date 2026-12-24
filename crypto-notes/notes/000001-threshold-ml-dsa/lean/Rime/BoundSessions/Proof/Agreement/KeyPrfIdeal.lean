import Rime.BoundSessions.Proof.Agreement.KeyPrfReal
import Rime.BoundSessions.Proof.KeyGeneration.PrfIdeal
open Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Box' HiddenKey triesWith)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Caller W boxFirst prfAnswer)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Kem
export Rime.Keygen.Kem (Cpl Cpl.map Cpl.refl Off off off_last on_tab)
end Rime.BoundSessions.Agreement.Keygen.Kem
namespace Rime.BoundSessions.Agreement.Keygen.Kem
export Rime.BoundSessions.Keygen.Kem (answer_steps count_below side_via)
end Rime.BoundSessions.Agreement.Keygen.Kem
namespace Rime.BoundSessions.Agreement.Keygen.Prf
export Rime.Keygen.Prf (leaves_mono leaves_via map_left on_bad prfs_false triesBy_via)
end Rime.BoundSessions.Agreement.Keygen.Prf
namespace Rime.BoundSessions.Agreement.Keygen.Prf
export Rime.BoundSessions.Keygen.Prf (Both Strung drawn draws_le lawBoth moved moved_avoids moved_keeps prf_ne serve_turned stepped_piece strings_fresh tries_ten turned withTries withTries_ne)
end Rime.BoundSessions.Agreement.Keygen.Prf
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.Prf
open Classical Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Agreement.Keygen.Kem
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G)
attribute [local irreducible] gaussianSample
theorem le_drawn [Fintype (HiddenKey G)] (c : Event) (B : Caller T) : (prfs (HiddenKey G) G.W.prf false).chance ((toPrf T c C' ld).run B) ≤
    (Game.on (lawBoth T) ((boxFirst T).via moved) (drawn C' ld) fun a s => (boxLast c a s).via moved).chance B := by
  rw [prfs_false, comp_on]
  refine on_tab (fun s U t U' => s.1 = t ∧ Off Strung U U' ∧ (t.lost ∨ t.piece ≠ none ∨ ∀ x, U (.inr (.inr (.inr ()), .piece x)) = none))
    ?_ ?_ ?_ B
  · exact .same _ fun x => .pure ⟨rfl, rfl, fun _ _ => rfl, .inr (.inr fun _ => rfl)⟩
  · rintro x ⟨s, ⟨⟩⟩ U _ U' ⟨rfl, o, i⟩
    change Box' T at s; change Tab (Both T) at U U'
    simp only [Law.nest, toPrf, serve_turned]
    erw [lazyT_map, lazyT_map]
    refine map_left (map_left ?_)
    by_cases n : x = .tries
    swap
    · rw [prf_ne C' ld n, drawn, withTries_ne _ _ _ n]
      refine ((off (moved_avoids _) o).left (leaves_of_path (leaves_via moved (answer_steps C' ld 10 s x)))).mono
        fun r r' ⟨⟨a, b, d⟩, f⟩ => ⟨a ▸ rfl, a ▸ rfl, b, ?_⟩
      have f := stepped_piece ld f n
      change r'.1.2.lost ∨ r'.1.2.piece ≠ none ∨ ∀ x, r.2 _ = none
      rw [← a]
      exact i.imp (fun l => (f.2 l).symm ▸ l) (.imp (fun q => f.1.symm ▸ q) fun q x => (d (.inr (.inr (.inr ()), .piece x)) trivial).1.trans (q x))
    subst n
    simp only [drawn, withTries, prfAnswer, triesWith]
    split_ifs with l
    · exact .pure ⟨rfl, rfl, o, i⟩
    split
    swap
    · exact .pure ⟨rfl, rfl, o, .inl rfl⟩
    rename_i m y pi _ _
    rw [Hop.via_map, lazyT_map, lazyT_map, triesBy_via]
    refine Cpl.map ((strings_fresh C' y.2.2.1 _ [] o fun x _ => ((i.resolve_left fun u => l (.inl u)).resolve_left fun u => u pi) x).mono
      fun r r' ⟨a, b⟩ => ?_)
    rw [← a]
    cases r.1
    · exact ⟨rfl, rfl, b, .inl rfl⟩
    · exact ⟨rfl, rfl, b, .inr (.inl nofun)⟩
  · rintro a ⟨s, ⟨⟩⟩ U _ U' ⟨rfl, o, -⟩
    change Box' T at s; change Tab (Both T) at U U'
    simp only [toPrf, serve_turned, side_via]
    erw [bind_map_left]
    rw [last_via (ρ := fun z => turned (.inr z)) (ρ' := moved) fun _ => rfl]
    exact (congrArg (lazy _ · U true) (bind_pure _)).trans_le (off_last (moved_avoids _) o)
theorem drawn_le (n : ∀ x, Countable (T.A x)) (c : Event) (B : Caller T) :
    (Game.on (lawBoth T) ((boxFirst T).via moved) (drawn C' ld) fun a s => (boxLast c a s).via moved).chance B ≤ (boxed C' ld 10 T c).chance B := by
  have : ∀ z, Countable (Both T z) := fun z => by
    rcases z with z | ⟨_, u⟩
    · exact count_below n z
    · cases u <;> infer_instance
  rw [boxed_eq, ← on_via moved moved_keeps]
  refine on_bad _ Eq (fun s => s.lost ∧ ¬ s.won) (fun x s b => ?_) (fun a s b => ?_) (fun g => (Cpl.refl _).mono fun a _ e => e ▸ ⟨rfl, rfl⟩)
    ?_ (fun g a s t e => e ▸ le_rfl) B
  · by_cases n : x = .tries
    · subst n; simp only [drawn, withTries, triesWith, b.1, true_or, ↓reduceIte]; exact b
    · rw [drawn, withTries_ne _ _ _ n]
      exact leaves_via _ (leaves_mono (answer_steps C' ld 10 s x) fun r u => ((stepped_piece ld u n).2 b.1).symm ▸ b)
  · simp only [boxLast, b.1, b.2, ↓reduceIte]; rfl
  rintro g x s _ rfl
  by_cases n : x = .tries
  swap
  · rw [drawn, withTries_ne _ _ _ n]; exact (Cpl.refl _).mono fun a _ e => e ▸ .inr ⟨rfl, rfl⟩
  subst n
  rw [tries_ten]
  simp only [drawn, withTries, triesWith]
  split_ifs with l
  · exact .pure (.inr ⟨rfl, rfl⟩)
  split
  swap
  · exact .pure (.inr ⟨rfl, rfl⟩)
  rw [Hop.via_map, fixed_map, fixed_map]
  refine Cpl.map ?_
  change Cpl _ (PMF.map some _) _
  refine fun F F' u => ?_
  rw [avg_map]
  refine draws_le g _ _ _ _ _ fun a b e => u _ _ ?_
  revert a b e
  rintro _ b (rfl | rfl)
  · exact .inl ⟨rfl, fun u => l (.inr u)⟩
  · exact .inr ⟨rfl, rfl⟩
end Rime.BoundSessions.Agreement.Keygen.Prf
