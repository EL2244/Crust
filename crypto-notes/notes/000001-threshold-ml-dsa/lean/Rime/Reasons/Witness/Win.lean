import Rime.Reasons.Witness.Later
open Common.Hop Rime.Bound Rime.Model Rime.Witness Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Rime.Reasons.Witness
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Witness
open Rime.Live.Sign.M (F)
open Shared.Games.Lifted.OneH.Live (Path path_bind path_map)
open Shared.Games.Roster.Core.Wit (path_iff path_bind_iff path_map_iff chance_pos chance_zero tally_in tally_out)
variable {ρ : Row}

section
variable {W : World ρ.n} {Φ : Face (signer ρ W)} {α : Type}
theorem asker_calls (f : Option Why → α) (l : Moves ρ W) (y vk) :
    (f <$> asker Φ l y vk).Calls Sum.isLeft 0 ∧ Law.Calls (!Sum.isLeft ·) (f <$> asker Φ l y vk) (l.length + 1) := by
  induction l with
  | nil => exact ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
  | cons c l ih =>
    refine ⟨⟨le_rfl, fun r => ?_⟩, Nat.le_add_left .., fun r => ?_⟩
    · show Prog.Calls _ (f <$> if r.1 = c.2 then _ else _) _
      split; exacts [ih.1, trivial]
    · show Law.Calls _ (f <$> if r.1 = c.2 then _ else _) _
      split; exacts [ih.2, trivial]
theorem law_of {Q : Type} {R : Q → Type} {m : Q → Bool} {q : Prog Q R α} {n} (k : q.Calls m n) : Law.Calls m q n := by
  induction q generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b _ => ih b (k b)
  | ask x f ih => exact ⟨k.1, fun r => ih r (k.2 r)⟩
variable {g : (z : Φ.Z) → Φ.V z} {x : Tests}
theorem no_name {l : Moves ρ W} {y vk s r} (p : Lifted.OneH.Live.Path g ((asker Φ l y vk).serve (host (nameless W) x Φ) s) r) (j) :
    r.1 ≠ some (.party j) := by
  induction l generalizing s with
  | nil =>
    obtain ⟨a, m, e⟩ := path_bind_iff.1 (show Lifted.OneH.Live.Path g ((answer (nameless W) x y s).via Φ.text >>= fun a => pure (a.1.2, a.2)) r from p)
    cases e
    rw [answer, Hop.via_bind] at m
    obtain ⟨b, -, m⟩ := path_bind_iff.1 m
    rw [Hop.via_map] at m
    obtain ⟨d, q, rfl⟩ := path_map_iff.1 m
    clear m p
    split at q
    · rw [nameless, Hop.via_map] at q
      obtain ⟨o, -, rfl⟩ := path_map_iff.1 q
      exact fun e => of_decide_eq_true (Option.filter_eq_some_iff.1 e).2 j rfl
    · cases q; nofun
  | cons c l ih =>
    obtain ⟨a, -, m⟩ := path_bind_iff.1 (show Lifted.OneH.Live.Path g (host (nameless W) x Φ (.inr c.1) s >>= fun a =>
      (if a.1.1 = c.2 then asker Φ l y vk else pure none).serve (host (nameless W) x Φ) a.2) r from p)
    split at m
    · exact ih m
    · cases m; nofun
theorem long_fails {k least weak} {f : Output ρ W × ℕ} {s} (h : f.1.ctx.length = 256) :
    ¬ Lifted.OneH.Live.Path g ((final k least weak f s).via Φ.text) true := fun p => by
  unfold final at p
  generalize s.description = o at p
  rcases o with _ | q
  · cases p
  rw [Option.elim_some, Hop.via_bind] at p
  obtain ⟨_ | G, -, p⟩ := path_bind_iff.1 p
  · cases p
  rw [Option.elim_some, Hop.via_bind] at p
  obtain ⟨a, -, p⟩ := path_bind_iff.1 p
  exact absurd (of_decide_eq_true p).1 (by omega)
end
theorem covered {W : World ρ.n} (m C' ld weak B ε) : ∃ a, Covers (W := W) m C' ld weak B ε a := by
  cases m <;> exact ⟨⟨_, _, _, _, _⟩, le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ => .inl le_rfl⟩
theorem met : Met := ⟨_root_.Rime.Witness.met.1, _root_.Rime.Witness.met.2.1, fun _ _ => covered, each_of fun ρ hρ C h _ hh Φ g st fo rp x => by
  refine ⟨capped_toy C h, hedged_toy C h, fun least weak => ?_⟩
  have size := (allowed_sizes ρ hρ.listed).1
  obtain ⟨D, a, -, d⟩ := exists_subsuperset_card_eq (n := ρ.t) (subset_univ {h}) (by simp; omega) (by simp; omega)
  obtain ⟨j, b, hj⟩ := exists_mem_ne (s := D) (by omega) h
  let S : SignerSet (setting ρ (W0 C h)) := ⟨D, d⟩
  have a : h ∈ S.1 := a (mem_singleton_self h)
  obtain ⟨K, l, go, path⟩ := path_sign x hρ hh fo rp hj S a b
  obtain ⟨y, dec⟩ := encoded true zero_small (η := fun _ => false) (by simp)
  obtain ⟨o, u, c⟩ := fo.call
  let f (d : Option Why) : Output ρ (W0 C h) := if d = some (.party (j + 1)) then out C h true y else { out C h true y with ctx := .replicate 256 0 }
  let p := f <$> asker Φ (toSign C h S) (.request (at' C h) (.sign (Witness.u 0) (update 0 j 1))) (vk0 C h _)
  obtain ⟨z, sends⟩ : p.Calls Sum.isLeft 0 ∧ Law.Calls (!Sum.isLeft ·) p _ := asker_calls ..
  have e (i) : (layered (.inl o) p : QuantumAdversary Φ (Option Why)).shadow i = .ask (.inl o) fun _ => p := layered_shadow _ p i
  have one (i) : ((layered (.inl o) p : QuantumAdversary Φ (Option Why)).shadow i).Calls Sum.isLeft 1 := e i ▸ ⟨le_rfl, fun _ => z⟩
  have t := (face_goes hρ fo go).2
  have run : Lifted.OneH.Live.Path g (((layered (.inl o) p : QuantumAdversary Φ (Option Why)).shadow (vk0 C h _)).serve (host (reasons _) x Φ) (st0 C h _))
      (out C h true y, now K [(0, h, .bind S 0 (format [] [])), (0, h, .offer), (0, h, .commit), (0, h, .offer)]) := by
    refine e _ ▸ path_bind (a := (u, st0 C h _)) (path_map c) ?_
    show Lifted.OneH.Live.Path g (Prog.serve _ (f <$> _) _) _
    rw [serve_map]
    exact path_map_iff.2 ⟨_, path _, Prod.ext (if_pos rfl) rfl⟩
  have last (n) (q : n ≤ 1) := (final_eq (counts ρ) least weak).symm ▸ t (counts ρ) least (if weak then Unbound else Unreleased)
    (out C h true y, n) true plain_zero (tested_path dec zero_small (by
      cases weak
      · rintro ⟨S', con, k, ⟨i, msg, m⟩, r⟩
        obtain rfl : S' = S := by have := mem_under.1 m; simp [now] at this; exact this.2.2.1
        obtain ⟨_, m, -⟩ := r h a hh
        simpa [now] using mem_under.1 m
      · intro i S' con m
        simpa [now, out, Live.Sign.msgOf, format] using mem_under.1 m)
      (within hh least (by simp [isOffer]; omega) (by simp [isCommit]; omega) (by simp +contextual)) q)
  refine ⟨layered (.inl o) p, _,
    ⟨mass_one, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, after_caps _ _ (law_of z)⟩⟩,
    ⟨fun _ _ => (), mass_one, fun _ => ⟨fun _ => ⟨.inl o, rfl, rfl⟩, le_rfl, le_rfl, after_caps _ _ (law_of z)⟩⟩,
    fun _ => ⟨_, _, _, singleton_nonempty _, rfl⟩,
    fun i => e i ▸ ⟨Nat.zero_le _, fun _ => sends⟩, fun _ => (after_caps _ (fun _ => True) sends).skel, fun i => law_of (one i),
    ⟨pos_counted 1, (tools.meets _ _ _ _ _).1 _ 1 fun i => law_of (one i)⟩, ?_, ?_, chance_zero ?_⟩
  · refine chance_pos fo.support ⟨_, (_, _), fo.first _ first_path, ?_, last 0 (Nat.zero_le _)⟩
    rw [serve_map]; exact path_map_iff.2 ⟨_, run, rfl⟩
  · obtain ⟨n, q⟩ := tally_in (c := Sum.isLeft) run 0
    exact chance_pos fo.support ⟨_, _, fo.first _ first_path, q, last n (by simpa using (tally_out q).2 1 (one _))⟩
  · rintro G ⟨i, r, -, m, v⟩
    rw [serve_map, e] at m
    obtain ⟨r, m₁, rfl⟩ := path_map_iff.1 m
    obtain ⟨w, -, m₂⟩ := path_bind_iff.1 m₁
    change Lifted.OneH.Live.Path G (Prog.serve _ (f <$> _) _) _ at m₂
    rw [serve_map] at m₂
    obtain ⟨r, m₃, rfl⟩ := path_map_iff.1 m₂
    refine long_fails (show (f r.1).ctx.length = 256 from ?_) v
    unfold f; rw [if_neg (no_name m₃ _)]; exact List.length_replicate⟩
end Rime.Reasons.Witness
