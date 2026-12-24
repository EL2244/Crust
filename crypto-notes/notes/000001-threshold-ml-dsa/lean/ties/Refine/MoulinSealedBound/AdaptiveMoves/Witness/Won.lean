import Refine.MoulinSealedBound.AdaptiveMoves.Witness.Run
import Refine.MoulinSealedBound.AdaptiveMoves.Witness.Roomy
/-! # The goals can be reached on the code -/
noncomputable section
namespace Refine.MoulinSealedBound.AdaptiveMoves
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness (Kind bytesIn tell toEach cohortOf replying greeting turn turns falls fall acting machine fieldsAt slots piece commonIn ownIn opened points Net Ready twin born handed bornParts handedParts hashAt Apart Chosen Unfailing making moving keysOf trueKey spoiling outright)
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same (upBidden)
open MoulinMajority (Fun Vals)
open MoulinMajority.Adaptive (Setup Party KeyInfo Table)
open MoulinMajority.Adaptive.Sessions (types pairOf)
open Refine.Moulin (Tables Rest upper)
open Moulin.Proof.Box (Ora Finds)
open MeasureTheory
open scoped ENNReal
open MoulinMajority.Witness.Keyed (s₁ key_facts)
open MoulinMajority.ByteMove.Wit (plainKem)
variable {G : Setup} {α β : Type} {T : Site} {K : MoulinMajority.Kem} {o : MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Tables G}

theorem ask_mem {x : Threshold.Move (onBytes T K G)} {k : x.Reply → Net T K G α} {c z} : z ∈ MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.outcomes o (.ask x k) c ↔
    ∃ r ∈ (fixed o ((modelOnBytes T K G).answer x c)).support, z ∈ MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.outcomes o (k r.1) r.2 := by
  have e : fixed o ((Prog.ask x k).serve (modelOnBytes T K G).answer c) = _ := Hop.fixed_bind ..
  rw [MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.outcomes, e, PMF.mem_support_bind_iff]; rfl
theorem bind_mem {p : Net T K G α} {f : α → Net T K G β} {c y z} (a : y ∈ MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.outcomes o p c) (b : z ∈ MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.outcomes o (f y.1) y.2) : z ∈ MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.outcomes o (p >>= f) c := by
  have e : fixed o ((p >>= f).serve (modelOnBytes T K G).answer c) = _ := (congrArg _ (Law.serve_bind ..)).trans (Hop.fixed_bind ..)
  unfold MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.outcomes; rw [e]; exact (PMF.mem_support_bind_iff ..).2 ⟨y, a, b⟩
/-- The game keeps the state of a machine that has fallen. -/
theorem frozen (p : Net T K G α) {i} : ∀ c : Config (onBytes T K G), c.log.Corrupt i → ∀ z ∈ MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.outcomes o p c, z.2.state i = c.state i := by
  induction p with
  | ret a => intro c _ z m; cases (PMF.mem_support_pure_iff ..).1 m; rfl
  | draw q k ih => intro c u z m; obtain ⟨b, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih b c u z m
  | ask x k ih =>
    intro c u z m
    obtain ⟨r, v, m⟩ := ask_mem.1 m
    suffices r.2.log.Corrupt i ∧ r.2.state i = c.state i from (ih _ _ this.1 z m).trans this.2
    cases x with
    | oracle y => cases (PMF.mem_support_pure_iff ..).1 v; exact ⟨u, rfl⟩
    | ideal d y => rw [Model.answer] at v; split_ifs at v <;> cases (PMF.mem_support_pure_iff ..).1 v <;> exact ⟨u, rfl⟩
    | corrupt j => cases (PMF.mem_support_pure_iff ..).1 v; split_ifs; exacts [⟨List.mem_cons_of_mem _ u, rfl⟩, ⟨u, rfl⟩]
    | step j run y =>
      rw [MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.fixed_step] at v
      cases (PMF.mem_support_pure_iff ..).1 v
      split_ifs with q
      exacts [⟨List.mem_cons_of_mem _ u, update_of_ne (fun e : i = j => q.1 (e ▸ u)) ..⟩, ⟨u, rfl⟩]
/-- The steps, falls and reads of one path, as a list. -/
theorem scripted {p : Net T K G α} {P} (h : Sent p P) : ∀ c, ∀ z ∈ MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.outcomes o p c, ∃ xs : List (Threshold.Move (onBytes T K G)), ∀ (β : Type) (a : β) y,
    Sent (MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.script xs a y) (fun _ => True) ∧ (a, z.2) ∈ MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.outcomes o (MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.script xs a y) c ∧ Law.Calls Threshold.Move.isOracle (MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.script xs a y) 0 ∧
    ∀ k n, Law.Calls k p n → Law.Calls k (MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.script xs a y) n := by
  induction p with
  | ret a => intro c z m; cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨[], fun _ _ _ => ⟨trivial, (PMF.mem_support_pure_iff ..).2 rfl, trivial, fun _ _ _ => trivial⟩⟩
  | draw q k ih =>
    intro c z m
    obtain ⟨b, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨xs, e⟩ := ih b (h b) c z m
    exact ⟨xs, fun β a y => ⟨(e β a y).1, (e β a y).2.1, (e β a y).2.2.1, fun k n u => (e β a y).2.2.2 k n (u b mb)⟩⟩
  | ask x k ih =>
    intro c z m
    obtain ⟨r, v, m⟩ := ask_mem.1 m
    obtain ⟨xs, e⟩ := ih r.1 (h.2 _ ((lower_one x h.1 o c).2 r v)) r.2 z m
    cases q : x.isOracle
    · exact ⟨x :: xs, fun β a y => ⟨⟨h.1, fun _ _ => (e β a y).1⟩, ask_mem.2 ⟨r, v, (e β a y).2.1⟩, ⟨by rw [q]; rfl, fun _ => (Nat.zero_sub _).symm ▸ (e β a y).2.2.1⟩,
        fun k n u => ⟨u.1, fun _ => (e β a y).2.2.2 k _ (u.2 _)⟩⟩⟩
    · obtain ⟨w, rfl⟩ : ∃ w, x = .oracle w := by cases x <;> first | exact ⟨_, rfl⟩ | cases q
      cases (PMF.mem_support_pure_iff ..).1 v
      exact ⟨xs, fun β a y => ⟨(e β a y).1, (e β a y).2.1, (e β a y).2.2.1, fun k n u => Law.calls_mono ((e β a y).2.2.2 k _ (u.2 _)) (Nat.sub_le ..)⟩⟩
/-- The call for a move. -/
def callOf : Threshold.Move (onBytes T K G) → Call G
  | .oracle (.inl z) => .ora z | .oracle (.inr (.inl f)) => .fn f | .oracle (.inr (.inr x)) => .spare x | .step i run x => .step i run (invFun upBidden x) | .corrupt i => .fall i | .ideal _ j => .key j
theorem script_lower (xs : List (Threshold.Move (onBytes T K G))) (a : α) (y) : (MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.script xs a y).via lower = script (xs.map callOf) a () := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rcases x with (_ | _ | _) | _ | _ | _ <;> exact congrArg (Prog.ask _) (funext fun _ => ih)
theorem calls_less {Q : Type} {R : Q → Type} {k : Q → Bool} {p : Prog Q R α} {f g : α → Prog Q R β} (h : ∀ a n, Law.Calls k (f a) n → Law.Calls k (g a) n) :
    ∀ n, Law.Calls k (p >>= f) n → Law.Calls k (p >>= g) n := by
  show ∀ n, Law.Calls k (p.bind f) n → Law.Calls k (p.bind g) n
  induction p with
  | ret a => exact h a
  | draw q c ih => exact fun n u b m => ih b n (u b m)
  | ask x c ih => exact fun n u => ⟨u.1, fun r => ih r _ (u.2 r)⟩
/-- The machines of C have fallen inside the two runs on bytes, each before it stored. -/
def Among (C : Finset (Party G)) (key : KeyInfo) (z : Config (onBytes T K G)) : Prop :=
  (∃ k rid, k.committee = 0 ∧ Stored (asRead z).log k ∧ MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Handover (asRead z).log k key rid) ∧ MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.fallen z = C ∧ ∀ i ∈ C, (z.state i).2.named = [] ∧
  if i ∈ G.members 0 then MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Inside 0 (born G) 2 (z.state i) else ∃ k, MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Inside 1 (handed G k) 2 (z.state i)
/-- A path on bytes that reaches the goal gives a chance above 0 on the code. -/
theorem clean_pos (hT : Suits T G K) {win : Goal (layered (gear K G)) α} (hw : Reads win) {A : Adversary G α} {p : Net T K G α} (e : ∀ c, fixed o (((A ()).via (passed T K)).serve (modelOnBytes T K G).answer c) =
    fixed o (p.serve (modelOnBytes T K G).answer c)) {S h x a z C key} (m : (a, z) ∈ MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.outcomes o p (MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.opening T K S h x)) (u : fixed o (MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.judge T K win a z) = .pure True)
    (v : Among C key z) (n : ¬ Twice (asRead z)) (r) : 0 < clean T K r win (Amid C key) A := by
  refine (MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.outright_pos (P := fun z => Among C key z ∧ ¬ Twice (asRead z)) (A := lifted T K A) (S := S) (h := h) (x := x) ?_ u ⟨v, n⟩).1.trans_le
    (outright_le hT r hw (fun _ q => q.2) (fun d e w c b q => ⟨b.log ▸ q.1.1, b.fallen.trans q.1.2.1, fun i mi => ?_⟩) A)
  · rw [lifted_eq, MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.outcomes, e]; exact m
  · have := q.1.2.2 i mi
    refine ⟨(b.bare i).2 this.1, ?_⟩
    split_ifs at this ⊢
    exacts [b.busy this.2, b.busy this.2.choose_spec]
abbrev flat : Site := ⟨fun _ => List.replicate 96 0⟩
/-- The path on which the goals are reached. -/
theorem winning : ∀ C, twin.Bears C → ∃ (xs : List (Threshold.Move (onBytes flat plainKem twin))) (f : Claim) (i : _) (u : _) (v : _) (o : _) (x : _) (z : _),
    (∀ (α : Type) (a : α) y, Sent (MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.script xs a y) (fun _ => True) ∧ (a, z) ∈ MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.outcomes o (MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.script xs a y) (MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.opening flat plainKem 0 0 x) ∧
      Law.Calls Threshold.Move.isOracle (MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.script xs a y) 0 ∧ Making.Paced (fun _ => MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.script xs a y) (77 * 256) 2) ∧ ¬ Twice (asRead z) ∧
    Among C f.1 z ∧ fixed o (MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.judge flat plainKem forged f z) = .pure True ∧ ∀ a ∈ [Guess.key f.1 s₁, .modP i f.1 u, .modQ i f.1 v], fixed o (MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.judge flat plainKem exposed a z) = .pure True := fun C hC => by
  have ready := MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.twin_ready
  have ev := MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.plain_even
  obtain ⟨A, key, c, -, run⟩ := MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Main.movesAcrossFalls twin ready Chain.table s₁ 0 key_facts.1 key_facts.2.2.1
  obtain ⟨o, ch, ap, un, new⟩ := MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Main.chosenExists twin ready flat plainKem 0 _ Chain.table A 0 ev MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.plain_keys fun j => MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.plain_decaps ..
  let at' (i : Party twin) : Option ℕ := if i ∈ C then some (if i ∈ twin.members 0 then 2 else 31) else none
  have bears : twin.Bears {i | (at' i).isSome} := by convert hC using 1; ext i; simp [at']
  obtain ⟨title, d, z, mz, made, next⟩ := (run flat plainKem ev).2 o 0 0 _ at' ch ap (un _ _) bears
  obtain ⟨key', title', c', z', mz', e⟩ := next _ (Hop.fixed_eval o (MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.noDraw_hash key)) (un _ _) (new _ _ _ _ _)
  let q : Net flat plainKem twin Unit := making flat plainKem at' >>= fun y => if y.1.1.committee = 0 then moving flat plainKem at' y else pure ()
  have sent : Sent q fun _ => True := (sent_making ready at').bind fun y len => by split_ifs with u; exacts [sent_moving ready at' u len, trivial]
  obtain ⟨xs, s⟩ := scripted sent _ ((), z') (bind_mem mz (by rw [if_pos made.secret.1]; exact mz'))
  have less (k n) (u : Law.Calls k (making flat plainKem at' >>= moving flat plainKem at') n) : Law.Calls k q n := calls_less (fun y n u => by split_ifs; exacts [u, trivial]) n u
  have pc := (run flat plainKem ev).1 at'
  have fl : MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.fallen z' = C := by
    ext i; rw [MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.mem_fallen, (e.fell i).1]
    by_cases m : i ∈ C <;> simp [at', m]
    split_ifs <;> decide
  obtain ⟨i, mi, si⟩ := MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.stands_in ready.1 ready.2.2.1 (MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.full ready.1 ready.2.2.1) subset_rfl ((hC 1).trans (Nat.le_succ _))
  obtain ⟨-, -, κ, rc, -⟩ := e.new i (mem_sdiff.2 ⟨mi, fl ▸ si⟩)
  have keep (P : Vals → Prop) (u : P (MoulinMajority.curve (twin.f 1) c' (twin.point i))) : Keeps (asRead z') i key' P :=
    ⟨MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.read_bad.not.2 (MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.mem_fallen.not.1 (fl ▸ si)), (key', MoulinMajority.curve (twin.f 1) c' (twin.point i), κ),
      by show _ ∈ List.map _ (z'.state i).2.named; rw [rc]; exact List.mem_singleton_self _, rfl, u⟩
  obtain ⟨-, e₁, e₂⟩ : key'.keyNo = key.keyNo ∧ key'.rho = key.rho ∧ key'.t = key.t := by simpa using e.same.2.1
  have w := e.within.2
  refine ⟨xs, (key', [], ⟨take 48 Chain.full, 0, fun _ => false⟩), i, MoulinMajority.both fun k => (MoulinMajority.curve (twin.f 1) c' (twin.point i) k).1, fun k => (MoulinMajority.curve (twin.f 1) c' (twin.point i) k).2,
    o, _, z', fun α a y => ⟨(s α a y).1, (s α a y).2.1, (s α a y).2.2.1, fun u => (s α a y).2.2.2 _ _ (less _ _ (pc.1 u)), fun u j => (s α a y).2.2.2 _ _ (less _ _ (pc.2 u j))⟩,
    w.2.2.1, ⟨⟨key, _, made.secret.1, e.within.1.2.2.2.1, e.handover⟩, fl, fun j m => ?_⟩, MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.judge_forged ch.1 w, fun a m => ?_⟩
  · by_cases u : j ∈ twin.members 0
    · have t : at' j = some 2 := by simp [at', m, u]
      have v := (made.fell j).2 2 t u (by omega) (by omega)
      rw [if_pos u, frozen _ z ((made.fell j).1.2 ⟨2, t, by omega⟩) _ mz']
      exact ⟨v.2.2 (by omega), v.1⟩
    · have t : at' j = some 31 := by simp [at', m, u]
      have one : j ∈ twin.members 1 := mem_filter.2 ⟨mem_univ _, by
        have a : j.val < 256 := j.2
        have b : ¬ j.val / 128 = 0 := fun b => u (mem_filter.2 ⟨mem_univ _, b⟩)
        show j.val / 128 = 1; omega⟩
      have v := (e.fell j).2 31 t (by omega) (by omega)
      rw [if_neg u]
      exact ⟨(v.2 one).2 (by omega), key, v.1 (.inl one)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    exacts [congrArg PMF.pure (eq_true ⟨⟨w.2.2.2.1, by rw [e₁, e₂]; exact made.secret.2.1⟩, w.1, w.2.1⟩), congrArg PMF.pure (eq_true ⟨keep _ rfl, w.1, w.2.1⟩),
      congrArg PMF.pure (eq_true ⟨keep _ fun _ => rfl, w.1, w.2.1⟩)]
theorem Paced.more {A : Adversary G α} {M M' r} (h : Paced A M r) (e : M ≤ M') : Paced A M' r := ⟨fun y => Law.calls_mono (h.1 y) e, h.2⟩
/-- The same path as calls on the code. -/
theorem winning_calls (wide : System.Platform.numBits = 64) (C) (hC : twin.Bears C) : ∃ (xs : List (Call twin)) (f : Claim) (i : _) (u : _) (v : _),
    (∀ (α : Type) (a : α), Law.Calls Call.isOra (script xs a ()) 0 ∧ Paced (script xs a) (2 ^ 58) 2) ∧
    (∀ A : Adversary twin Claim, A () = script xs f () ∨ A () = .ask (.ora (.h [])) (fun _ => script xs f ()) → ∀ r, 0 < clean flat plainKem r forged (Amid C f.1) A ∧
      0 < clean flat plainKem r (fun g z => (· ∧ g.1 = f.1) <$> forged g z) (Amid C f.1) A) ∧
    ∀ r, ∀ a ∈ [Guess.key f.1 s₁, .modP i f.1 u, .modQ i f.1 v], 0 < clean flat plainKem r exposed (Amid C f.1) (script xs a) := by
  obtain ⟨xs, f, i, u, v, o, x, z, a, n, b, c, d⟩ := winning C hC
  let y : Start (gear plainKem twin) := (([], ()), fun _ => none)
  have same (α) (g : α) (c) := (lowered (a α g y).1 o c).1
  simp only [script_lower] at same
  have c' : fixed o (MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.judge flat plainKem (fun g z => (· ∧ g.1 = f.1) <$> forged g z) f z) = .pure True := by
    rw [MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.judge, Hop.via_map, Hop.fixed_map, show fixed o (Prog.via _ _) = _ from c, PMF.pure_map]
    exact congrArg PMF.pure (eq_true ⟨trivial, rfl⟩)
  refine ⟨xs.map callOf, f, i, u, v, fun α g => ⟨?_, ?_⟩, fun A e r => ?_,
    fun r g m => clean_pos (suits_twin wide) reads_exposed (same _ g) (a _ g y).2.1 (d g m) b n r⟩
  · rw [← script_lower xs g y]
    exact lower_calls _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) _ _ (a α g y).2.2.1
  · have := (lower_paced (a α g y).2.2.2).more (M' := 2 ^ 58) (by norm_num)
    rwa [script_lower] at this
  · have eq (k) : fixed o (((A ()).via (passed flat plainKem)).serve (modelOnBytes flat plainKem twin).answer k) =
        fixed o ((MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.script xs f y).serve (modelOnBytes flat plainKem twin).answer k) := by rcases e with e | e <;> rw [e] <;> exact same _ f k
    exact ⟨clean_pos (suits_twin wide) reads_forged eq (a _ f y).2.1 c b n r,
      clean_pos (suits_twin wide) (fun g _ _ e₁ e₂ => congrArg _ (reads_forged g _ _ e₁ e₂)) eq (a _ f y).2.1 c' b n r⟩
theorem canBeWon_holds : CanBeWon := fun wide => ⟨flat, plainKem, suits_twin wide, MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.plain_fits _ (by norm_num [twin]) _ (by norm_num [twin]), fun C hC =>
  let ⟨xs, f, i, u, v, a, b, c⟩ := winning_calls wide C hC
  ⟨xs, f, s₁, i, u, v, a, fun e => by simpa [s₁] using congrFun e ⟨768, by norm_num⟩, fun r => ⟨(b _ (.inl rfl) r).1, c r⟩⟩⟩
open Shared.Gauss.Top (mass_one after_caps layered_shadow) in
theorem canBeWonQuantum_holds : CanBeWonQuantum := fun wide => ⟨flat, plainKem, suits_twin wide, MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.plain_fits _ (by norm_num [twin]) _ (by norm_num [twin]), fun C hC => by
  obtain ⟨xs, f, -, -, -, a, b, -⟩ := winning_calls wide C hC
  obtain ⟨u, v⟩ := a _ f
  have s := funext (layered_shadow (I := Unit) (Call.ora (G := twin) (.h [])) (script xs f ()))
  refine ⟨Shared.Gauss.Top.layered (.ora (.h [])) (script xs f ()), f.1, ⟨mass_one, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, after_caps _ _ u⟩⟩, ?_⟩
  rw [show Quantum.Attacker.shadow _ = _ from s]
  exact ⟨⟨fun _ => ⟨Nat.zero_le _, fun _ => v.1 ()⟩, fun i => ⟨Nat.zero_le _, fun _ => v.2 i⟩⟩, fun r => (b _ (.inr rfl) r).2⟩⟩
end Refine.MoulinSealedBound.AdaptiveMoves
