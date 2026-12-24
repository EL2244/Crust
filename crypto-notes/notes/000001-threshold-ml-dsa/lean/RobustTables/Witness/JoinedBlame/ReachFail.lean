import RobustTables.Witness.JoinedBlame.Reach
import RobustTables.Witness.JoinedBlame.FalseAccount
import RobustTables.Witness.JoinedBlame.Signs
import RobustTables.Witness.Joined.Allowed

/-! # Blame with joined accounts and the run on messages: the coordinator reaches a failed check and takes the accounts -/
noncomputable section
namespace RobustTables.Witness.Knitted
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit Bench
open Firm.Joint (hand wider Record Matter Board sourcesOf flat Allowed Net Dossier ending noted fails joinedRun)
open RobustTools (Checks Accounting Committing Lies veil only holding)
open RobustTables.Knitting (Fns Hid Records more keysIn boardOf worldOf statedOf recordOf)
open RobustTables.Sworn (Keys)
open Adaptive.Records (Scheme)
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party} {α β : Type}
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C} {t : J.Streams C} {ε : ℝ} {n : Name}
set_option linter.unusedSectionVars false
namespace Failing
open Clerk Counts
open RobustTables.Witness.Run (blankKnown blankOffer)
variable {u : State J C} {b : Keys J.Y}

/-- The keys for claims never change. -/
theorem keys_stay (A : J.Player C α) : Ends U w Q key g t (fun _ _ b' => b'.key = b.key) A u b := fun y hy => by
  rw [run_eq] at hy
  refine lawWith_inv (Inv := fun v : Keys J.Y × Unit => v.1.key = b.key) (fun x v e =>
    lawWith_inv (Inv := fun v : Keys J.Y × Unit => v.1.key = b.key) (fun z ⟨c, _⟩ e r hr => ?_) _ e) _ rfl y hy
  rcases z with z | z
  · rw [desk_left, PMF.mem_support_pure_iff] at hr; rw [hr]; exact e
  · rw [desk_right, PMF.mem_support_map_iff] at hr
    obtain ⟨a, ha, rfl⟩ := hr
    cases z
    case sign => obtain ⟨_, -, rfl⟩ := mem_lawWith_map.1 ha; exact e
    all_goals rw [mem_lawWith_pure.1 ha]; exact e
/-- The named streams of accounts are `o`, and no account has been given. -/
def Unsworn (o : Option (X.Side × J.Streams C)) (O : J.Oath C) : Prop := O.fixed = o ∧ ∀ j c, O.proved j c = none
/-- Code with no move that asks for an account, or that names the streams first, keeps this. -/
theorem unsworn_stays {o} {A : J.Player C α} {c : Bytes ⊕ J.Deed C → ℕ} (hp : ∀ j x, 1 ≤ c (.inr (.prove j x))) (hf : o = none → ∀ a k, 1 ≤ c (.inr (.fix a k))) (h : Takes c A 0)
    (e : Unsworn o u.2.2) : Ends U w Q key g t (fun _ u _ => Unsworn o u.2.2) A u b := fun y hy => by
  rw [run_eq] at hy
  generalize (b, ()) = v at hy
  induction A generalizing u v with
  | ret a => rw [mem_lawWith_pure.1 hy]; exact e
  | draw l k ih => obtain ⟨c, hc, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy; exact ih c (h c hc) e v hy
  | ask x k ih =>
    obtain ⟨z, hz, hy⟩ := mem_lawWith_seq.1 hy
    refine ih z.1.1 ((h.2 _).mono (Nat.sub_le ..)) ?_ z.2 hy
    obtain ⟨s, K, O⟩ := u
    refine lawWith_leaves (P := fun r => Unsworn o r.2.2.2) ?_ _ z hz
    rcases x with x | x
    · exact lv_bind (lv_true _) fun _ _ => e
    cases x
    case prove => exact absurd ((hp ..).trans h.1) (Nat.not_succ_le_zero 0)
    case fix =>
      cases o
      exacts [absurd ((hf rfl ..).trans h.1) (Nat.not_succ_le_zero 0), ⟨by rw [show O.fixed = _ from e.1]; rfl, e.2⟩]
    case move => exact lv_bind (lv_true _) fun _ _ => e
    case secret =>
      refine lv_bind (P := fun r : _ × J.Oath C => Unsworn o r.2) ?_ fun _ c => c
      rw [deed]; split
      exacts [lv_bind (lv_true _) fun _ _ => e, e]
    all_goals exact lv_bind (P := fun r : _ × J.Oath C => Unsworn o r.2) (lv_bind (lv_true _) fun _ _ => e) fun _ c => c
/-- The moves that ask for an account or name the streams. -/
def sworn : Bytes ⊕ J.Deed C → ℕ | .inr (.prove ..) | .inr (.fix ..) => 1 | _ => 0
theorem passed_unsworn (c : X.Player α) : Takes sworn (Knit.passed (J := J) (C := C) c) 0 := by
  induction c with
  | ret x => exact .pure trivial
  | draw μ f ih => exact fun b _ => ih b
  | ask x f ih =>
    rcases x with z | x
    · exact ⟨le_rfl, ih⟩
    · refine ⟨le_rfl, fun r => ?_⟩
      cases r
      exacts [.pure trivial, ih _]
variable {Z : J.Cheats C} {N : J.Net Z.σ}
/-- The order for the key names the streams of accounts. -/
theorem key_names (m : Meek Z n) : Ends U w Q key g t (fun _ u _ => Unsworn (some ({}, 0, 0)) u.2.2) (network Z (.inr .key) N) (State.first J C) b := by
  have first : Unsworn none (State.first J C).2.2 := ⟨rfl, fun _ _ => rfl⟩
  have stay {α : Type} {A : J.Player C α} {u b} := unsworn_stays (U := U) (w := w) (Q := Q) (key := key) (g := g) (t := t) (u := u) (b := b) (o := none) (A := A) (c := sworn)
    (fun _ _ => le_rfl) fun _ _ _ => le_rfl
  simp only [Knit.network, Knit.aloud, m.hear, m.fix, pure_bind, LawfulMonad.bind_assoc]
  refine ends_then (stay (.map (passed_unsworn _)) first) fun _ _ _ e => ends_then (stay (Signing.free_forM (fun _ => .map (Cost.call (w := sworn) (Sum.inr (.secret _)))) _) e) ?_
  rintro _ ⟨s, K, O⟩ _ e
  exact ends_seq (on_fix (unsworn_stays (fun _ _ => le_rfl) nofun (Signing.skip (JoinedSigning.does_takes _ rfl) fun _ => Signing.skip (JoinedSigning.naming_free ..) fun _ => .pure trivial)
    ⟨by rw [show O.fixed = none from e.1]; rfl, e.2⟩))
theorem meek_player (T : Lines J C) : Meek (rooted (player T)) n := by constructor <;> intros <;> rfl
/-- One step of the coordinator beside written cheaters that spoil the check. -/
theorem together_fails {T : Lines J C} (fine : X.Fine C U.1 ε) (ok : J.Ok C) (room : ∀ j (r : J.Record), r.said.length = 1 → Allowed C (J.account n j r)) (hk : KeyTest key.2)
    (hi : T.i ∈ X.crew n ∩ C) (flat : J.R.blocks n = none) {next : Books p → Turn p} {a : ℕ} (first' : next {} = .batch n a) (admits : Books.Admits {} X Q (.batch n a))
    (far : ∀ S, Far g S) (signs : ∀ j ∉ C, Signs b j) {flag : Bool} (gives : ∀ r, T.account (.inr (n, r)) = none ↔ flag = false)
    (spoils : ∀ L ⊆ (X.attempts n).toFinset, ∀ G, Run.Alike (Run.blankGround J.R) G → Spoils U w g n G T L)
    (odd : ∀ L ⊆ (X.attempts n).toFinset, ∀ μ (b' : Keys J.Y), b'.key = b.key → ∀ G, Run.Alike (Run.blankGround J.R) G → ∀ a E s K, Sent U w g n G T L a E →
      Knitting.Kept U w key (routes g).low s K → Before key n μ G L (outOf s) →
        Odd U w key g t n T s ({}, 0, 0) b' ⟨second g n (replyTo n L (first g n) a), [(first g n, T.say T.i)], some (T.reveal E T.i ())⟩) :
    Ends U w Q key g t (fun r u _ => (∃ j ∈ X.crew n ∩ C, r.1.batches = [(n, .inl (if flag then { named := {j} } else { late := {j} }))]) ∧ r.2.off ⊆ C ∧ ¬ r.2.stalled ∧
      u.1.1.1.1.chosen n = none ∧ ¬ u.1.1.2.2 ∧ ∀ j ∈ X.crew n \ C, ∃ r, u.2.2.proved j (.inr (n, r)) ≠ none) (together (rooted (player T)) Q next 1) (State.first J C) b := by
  refine together_ends (flag := flag) (S := fun u b' => (Unsworn (some ({}, 0, 0)) u.2.2 ∧ b'.key = b.key) ∧ Knitting.Kept U w key (routes g).low u.1 u.2.1)
    (P := fun M u => M.off ⊆ C ∧ ¬ M.stalled ∧ u.1.1.1.1.chosen n = none ∧ ¬ u.1.1.2.2 ∧ ∀ j ∈ X.crew n \ C, ∃ r, u.2.2.proved j (.inr (n, r)) ≠ none) (meek_player T) fine.ok
    (fun x N u b' hx s => (((unsworn_stays (o := some ({}, 0, 0)) (fun _ _ => le_rfl) nofun ((JoinedSigning.network_takes (.inr x) N).mono (by rcases hx with rfl | rfl | rfl <;> exact le_rfl)) s.1.1).and
      (keys_stay _)).and (ends_kept fine _ s.2)).mono fun _ _ _ e => ⟨⟨e.1.1, e.1.2.trans s.1.2⟩, e.2⟩) ?_ hk first' admits
    (((key_names (n := n) (meek_player T)).and (keys_stay _)).and (ends_kept fine _ (first_kept fine)))
  rintro L sub M bM ⟨s, K, O⟩ b' ⟨⟨o, k⟩, kept⟩ un
  have step : Ends U w Q key g t (fun _ u c => (∃ μ, Run.Prepared key n μ (outOf u.1)) ∧ u.2.2 = O ∧ c = b') (turn (.offer n (Run.blankOffer J.R))) (s, K, O) b' := by
    obtain ⟨⟨s, T, br⟩, τ, ⟨⟩⟩ := s
    exact on_turn (Run.on_offer un.1 fun μ => ⟨⟨μ, un.2 μ⟩, rfl, rfl⟩)
  rw [run_rooted]
  have tail (s' K') μ (kept : Knitting.Kept U w key (routes g).low s' K') (ready : Run.Prepared key n μ (outOf s')) := fail_ends (Q := Q) (t := t) (N := M) (b := b') fine ok room hi flat sub far
    (fun j hj m => by rw [k]; exact signs j hj m) o.1 o.2 ⟨bM.1.1, fun x hx => (List.mem_map.1 hx).elim fun a e => e.2 ▸ bM.1.2 _ (.inr (by
      obtain ⟨y, hy, c⟩ := List.mem_filterMap.1 e.1
      cases y <;> simp_all)), Nat.zero_le _⟩ kept ready gives (spoils L sub) (odd L sub μ b' k)
  have offer : tell (player T) (.offer n) M = pure ((Run.blankOffer J.R, []), M) := rfl
  simp only [Knit.run, offer, pure_bind] at tail ⊢
  refine ends_then (step.and (ends_kept fine _ kept)) ?_
  rintro _ ⟨s', K', _⟩ _ ⟨⟨⟨μ, ready⟩, rfl, rfl⟩, kept'⟩
  refine (ends_skip (offer_stays (by rw [show s'.1.2.1 = _ from ready.track]; simp)) (tail s' K' μ kept' ready)).mono ?_
  rintro r u _ ⟨a, c, d, e, f⟩
  refine ⟨a.imp fun _ q => ⟨q.1, q.2.1⟩, by simpa [bM.2.1] using c, fun s => bM.2.2 (d.1 s), by_contra fun o => ?_, by simpa using e.broken, f⟩
  obtain ⟨K₁, o⟩ := Option.ne_none_iff_exists'.1 o
  simpa using e.first K₁ o
variable (C n) in
/-- Cheaters that send zeros and commit to the digest `h`. At the reveal `i` shows 1 less the sum of the honest entries, and the others show zero. They give no account. -/
def dodger (i : p.Party) (h : J.R.Dg) : Lines J C :=
  ⟨i, fun _ => default, fun _ _ => h, fun a l _ => if l = i then 1 - ∑ j ∈ X.crew n \ C, ((a j).getD default).1 () else 0, fun _ => none⟩
/-- The hash of tallies gives `h` on each entry of a cheater under the zero salt. -/
def Unbound (w : Hid J C) (g : Fns J C) (h : J.R.Dg) : Prop := ∀ κ, ∀ j ∈ C, ∀ e, (fixedOf w g).hash (.commit κ j e 0) = h
end Failing
open Clerk Failing

/-- **The coordinator reaches a failed check, takes the joined accounts and counts a cheater as late.** The rule names first a batch with no fold and a corrupt preparer, and the empty books
admit it. The cheaters name zeros, give a root at the lock, send zeros in the run, commit, and reveal entries that make the sum 1, under a hash that opens each of their reveals. They give no
account and are silent in step 4. After one step the books hold the batch with an event on one late cheater, and each honest preparer has given the account of its run. Only cheaters
are noted, there is no stall, nobody has passed, and the run is not broken. -/
theorem joined_together_accounts (fine : X.Fine C U.1 ε) (ok : J.Ok C) (room : ∀ j (r : J.Record), r.said.length = 1 → Allowed C (J.account n j r)) (hk : KeyTest key.2) {i : p.Party}
    (hi : i ∈ X.crew n ∩ C) (flat : J.R.blocks n = none) {next : Books p → Turn p} {a : ℕ} (first : next {} = .batch n a) (admits : Books.Admits {} X Q (.batch n a)) (w : Hid J C)
    (g : Fns J C) (t : J.Streams C) (b : Keys J.Y) (h : J.R.Dg) (loose : Unbound w g h) (far : ∀ S, Far g S) (signs : ∀ j ∉ C, Signs b j) :
    ∀ y ∈ (Bench.run U w Q key g t (together (rooted (player (dodger C n i h))) Q next 1) (State.first J C) b).support,
      (∃ j ∈ X.crew n ∩ C, y.1.1.1.batches = [(n, .inl { late := {j} })]) ∧ y.1.1.2.off ⊆ C ∧ ¬ y.1.1.2.stalled ∧ y.1.2.1.1.1.1.chosen n = none ∧ ¬ y.1.2.1.1.2.2 ∧
        ∀ j ∈ X.crew n \ C, ∃ r, y.1.2.2.2.proved j (.inr (n, r)) ≠ none :=
  together_fails (T := dodger C n i h) (flag := false) fine ok room hk hi flat first admits far signs (fun _ => iff_of_true rfl rfl)
    (fun _ _ _ _ _ E _ => ⟨fun j hj => loose _ j (mem_inter.1 hj).2 _, by
      rw [show ∑ j ∈ X.crew n ∩ C, (dodger C n i h).reveal E j () = _ from (sum_ite_eq' ..).trans (if_pos hi), add_sub_cancel]; exact one_ne_zero⟩)
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => nofun
/-- **A false account is given, answered and named.** The first batch has no fold and one corrupt preparer `i`. It names zeros, gives a root at the lock, sends its true message, and commits to and
reveals its true entry plus 1, under any hash. The check fails. It then runs the code of an honest prover on its record, with a signature that passes. All honest holders answer, and the
cheaters are silent in step 4. After one step the books hold the batch with `i` as named, and each honest preparer has given its account. Only cheaters are noted, there is no stall, nobody has
passed, and the run is not broken. It needs coins that meet no node and weights of rows on words that are units. -/
theorem joined_false_account_named (fine : X.Fine C U.1 ε) (ok : J.Ok C) (room : ∀ j (r : J.Record), r.said.length = 1 → Allowed C (J.account n j r)) (hk : KeyTest key.2) {i : p.Party}
    (one : X.crew n ∩ C = {i}) (flat : J.R.blocks n = none) {next : Books p → Turn p} {a : ℕ} (first : next {} = .batch n a) (admits : Books.Admits {} X Q (.batch n a)) (w : Hid J C)
    (g : Fns J C) (t : J.Streams C) (b : Keys J.Y) (far : ∀ S, Far g S) (units : Units g) (signs : ∀ j ∉ C, Signs b j) (sign : Bytes → J.Y.Γ.Sig)
    (own : ∀ m, J.Y.Γ.checks (b.key i).1 m (sign m)) :
    ∀ y ∈ (Bench.run U w Q key g t (together (rooted (player (forger U g n i sign))) Q next 1) (State.first J C) b).support,
      y.1.1.1.batches = [(n, .inl { named := {i} })] ∧ y.1.1.2.off ⊆ C ∧ ¬ y.1.1.2.stalled ∧ y.1.2.1.1.1.1.chosen n = none ∧ ¬ y.1.2.1.1.2.2 ∧
        ∀ j ∈ X.crew n \ C, ∃ r, y.1.2.2.2.proved j (.inr (n, r)) ≠ none := fun y hy => by
  obtain ⟨⟨j, hj, e⟩, rest⟩ := together_fails (T := forger U g n i sign) (flag := true) fine ok room hk (one ▸ mem_singleton_self i) flat first admits far signs
    (fun _ => iff_of_false nofun nofun) (fun _ sub _ like => forger_spoils fine ok flat sub one like)
    (fun _ sub _ _ k _ like _ _ _ _ h kept st => forger_odd fine ok room flat sub one far units (k ▸ own) like h kept st _) y hy
  obtain rfl : j = i := mem_singleton.1 (one ▸ hj)
  exact ⟨e, rest⟩
/-- **The premises of both are met** among 4 holders with one cheater and a stock key, for each scheme and length of digests, at caps of `2^16` rows, 9 inputs and 5 levels, under the rule of the
witnesses and each cap of 36 attempts or more. The keys of a correct scheme sign, and the cheater has a signature that passes for each text. -/
theorem joined_together_accounts_met : ∃ (p : Profile) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁) (key : Key), p.N = 4 ∧ p.f = 1 ∧ key.2 ∈ Stock.key.support ∧ KeyTest key.2 ∧
    ∀ (Γ : Scheme) (d : ℕ), ∃ (C : Finset p.Party) (U : Sets p.Party p.f) (J : X.Knit) (r : J.Reader) (n : Name) (i : p.Party), KnitFits J r.bundles C U Γ d ∧ J.R.blocks n = none ∧
      X.crew n = univ ∧ C = {i} ∧ (X.attempts n).length = 36 ∧ (∀ j (r : J.Record), r.said.length = 1 → Allowed C (J.account n j r)) ∧
      (∀ k ≥ 1, ∀ msg, rule X k msg {} = .batch n 1) ∧ (∀ Q ≥ 36, Books.Admits {} X Q (.batch n 1)) ∧ (∃ (g : Fns J C) (h : J.R.Dg), (∀ w, Unbound w g h) ∧ ∀ S, Far g S) ∧
      (∀ g₀ : Fns J C, ∃ g : Fns J C, routes g = routes g₀ ∧ (∀ S, Far g S) ∧ Units g) ∧
      ((∀ k ∈ J.Y.Γ.keygen.support, ∀ m, ∀ s ∈ (J.Y.Γ.sign k.2 m).support, ∃ σ, s = some σ ∧ J.Y.Γ.checks k.1 m σ) →
        ∀ b : Keys J.Y, (∀ j, b.key j ∈ J.Y.Γ.keygen.support) → (∀ j, Signs b j) ∧ ∃ sign : Bytes → J.Y.Γ.Sig, ∀ m, J.Y.Γ.checks (b.key i).1 m (sign m)) := by
  obtain ⟨p, X, _, _, key, hN, hf, hs, hk, all⟩ := joined_together_met
  refine ⟨p, X, ‹_›, ‹_›, key, hN, hf, hs, hk, fun Γ d => ?_⟩
  obtain ⟨C, U, J, r, n, fits, flat, whole, one, len, first, adm, -⟩ := all Γ d
  obtain ⟨i, rfl⟩ := card_eq_one.1 one
  refine ⟨_, U, J, r, n, i, fits, flat, whole, rfl, len, fun j x e => fits.allowed n j x (by omega), first, adm, ?_, fun g₀ => ?_, fun h b hb => ⟨fun j => h _ (hb j), ?_⟩⟩
  · let g₀ : Fns J {i} := fun z => (Knitting.laws J {i} (fun _ => unif Out, fun _ => .pure 0) z).support_nonempty.some
    obtain ⟨g', -, -, same, -, far⟩ := joined_far_met fits.large.2 (fun | .inl (.inr (.inr _)) => (default : J.R.Dg) | z => g₀ z : Fns J {i})
    refine ⟨g', default, fun w _ _ _ _ => ?_, far⟩
    simp only [Run.Fixed.hash, fixedOf, same]; rfl
  · choose x hx using fun c => Joined.exists_far (fits.large.2 c) (J.Y.node c)
    refine ⟨fun | .inr (.inl (.step _ d _)) => (d, fun c => (1, x c)) | z => g₀ z, funext fun z => ?_, fun S c => .inr fun _ _ _ => hx c, fun _ _ _ => ⟨fun _ => isUnit_one, fun _ => isUnit_one⟩⟩
    rcases z with (((z | z | l | z | z) | (z | z | z | l) | z) | z) | z <;> rfl
  · choose sign hs using fun m => (J.Y.Γ.sign (b.key i).2 m).support_nonempty.elim fun s q => (h _ (hb i) m s q).imp fun _ e => e.2
    exact ⟨sign, hs⟩

end RobustTables.Witness.Knitted
