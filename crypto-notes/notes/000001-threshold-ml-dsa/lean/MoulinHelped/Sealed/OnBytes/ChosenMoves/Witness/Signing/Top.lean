import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.Signing.Lap
/-! # The runs that sign and win, and the control on the tag test -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinHelped.Sessions (types Mac Memory Need Out Batch Phase hear send pairOf)
open MoulinHelped.ByteMove.Two (Tri Sit tb zeros commonOf privateOf listOf handOf sumOf Plain ownOf outOf)
open MoulinHelped.ByteMove.Two (trio_on0 trio_ok)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Keys.Making.Seen
open MoulinHelped.Sealed.OnBytes.Run.Later (Sequel Before request)
open MoulinHelped.Sealed.OnBytes.Keys.Making (Off)
open MoulinHelped.Sealed.OnBytes.Run (eval_mem)
variable {S : Plot} {U : Sequel} {j : Sit} {a : (x : Wish Tri) → x.Ans}

theorem told_bids (o) (l : List (Sit × Bid)) (c : Board) : told o (l.map fun x => (x.1, .inr x.2)) c = after o l c := by
  induction l generalizing c with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, told_cons, ih, after_cons]
/-- The moves of both runs, at each of some tables. -/
theorem runs_at (ok : S.Ok) (ok' : U.Ok S.key S.v) {ι : Type} {o : ι → (z : Octet Tri) → Octet.Ans Tri z}
    (tb : ∀ m, ∃ γ, ∃ a : (i : Sit) → (x : Wish Tri) → x.Ans, Valued γ S.g S.T U.T ∧ (∀ i, Calm γ S.T i (a i)) ∧
      Follows S.key (o m) a) :
    ∃ l, (∀ x ∈ l, (∃ n < 32, x.2 = .inr (bid S n x.1)) ∨ ∃ n < 25, x.2 = moveAt S.key U n x.1) ∧ ∀ m, Runs S.key S.v U 25 ∅ (told (o m) l start) := by
  obtain ⟨l₀, s₀, h₀⟩ := stands_at ok tb 32 le_rfl
  have lv (j) : lvl 32 ∅ j = 32 := lvl_out (notMem_empty j)
  refine all_rounds (N := 25) (P := fun n D => ∃ l, (∀ x ∈ l, (∃ n < 32, x.2 = .inr (bid S n x.1)) ∨ ∃ n < 25, x.2 = moveAt S.key U n x.1) ∧ ∀ m, Runs S.key S.v U n D (told (o m) l start))
    (fun n hn D j hj ⟨l, s, h⟩ => ⟨l ++ [(j, moveAt S.key U n j)], fun x u => (List.mem_append.1 u).elim (s x) fun u => .inr ⟨n, hn, by rw [List.mem_singleton.1 u]⟩, fun m => ?_⟩)
    (fun n _ ⟨l, s, h⟩ => ⟨l, s, fun m => (h m).next⟩) ⟨l₀.map fun x => (x.1, .inr x.2), fun x u => ?_, fun m => ?_⟩ 25 le_rfl
  · obtain ⟨γ, a, V, q, st⟩ := tb m
    have h := h m
    rw [told_snoc]
    generalize told (o m) l start = c at h ⊢
    obtain ⟨u, u', e, cl⟩ := st c j (moveAt S.key U n j) h.clear (h.may ok.home hj)
    have dk := h.desk j; rw [lvl_out hj] at dk
    obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := moves ok' ok.home (ok.table ▸ V) (q j) hn dk
    dsimp only
    rw [e]
    exact h.step hj cl d₁ d₂.1 d₂.2 d₃ d₄ d₅
  · obtain ⟨y, w, rfl⟩ := List.mem_map.1 u
    obtain ⟨n, a, b⟩ := s₀ y w
    exact .inl ⟨n, a, congrArg Sum.inr b⟩
  · rw [told_bids]
    have h := h₀ m
    refine runs_start h.clear (fun j => ?_) h.marks (fun j => (h.line j).1) (h.stored ⟨s0, lv _⟩)
    obtain ⟨a, -, b, -, c⟩ := h.desk j
    rw [lv] at c
    exact ⟨a, b, (if_neg (by omega)).mp c⟩
set_option exponentiation.threshold 2100 in
theorem tri_fits : Fits Tri (2 ^ 128 + 5 * (2 ^ 59 - 3)) ((2 ^ 59 - 3) + Tri.n) :=
  ⟨⟨trio_ok, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by norm_num [ChosenMoves.moves, ByteMove.Two.trio]⟩, by norm_num [ChosenMoves.own, ByteMove.Two.trio]⟩
theorem signs : Signs := by
  obtain ⟨S, ok⟩ := plot
  obtain ⟨U, ok'⟩ := Run.Later.sequel S.key S.v ok.home fun _ => rfl
  obtain ⟨f, e, tb⟩ := tablePart S.g S.T U.T S.key
  obtain ⟨l, -, h⟩ := runs_at ok ok' (o := tableAt S.g f e) fun m => let ⟨γ, a, v, q, _, st⟩ := tb m; ⟨γ, a, v, q, st⟩
  refine ⟨Tri, kem, S.g, f, e, l, S.key, [], one, Run.Later.signature S.key, trio_ok, kem_sized, MoulinHelped.ByteMove.Wit.plain_fail, ok.home ▸ trio_on0, rfl, rfl, tri_fits, fun m => ?_⟩
  obtain ⟨_, a, -, -, mem, -⟩ := tb m
  obtain ⟨e₁, e₂, e₃, e₄, e₀, e₅, e₆, e₇⟩ := (h m).ends ok' ok.home
  refine ⟨_, mem _, e₁, e₂, e₃, e₄, e₀, e₅, ok.table ▸ e₇, ok.table ▸ Run.Later.valid S.key [], [0], ?_⟩
  show fixed _ (Prog.via _ ((Prog.via _ _ : Prog _ _ Prop) >>= _)) = _
  rw [Hop.via_bind, Hop.fixed_bind, Common.via_via, fixed_through _ S.g _ fun _ => rfl]
  have valid : fixed S.g (do KeyOnly.accepts hash 55 (S.key.pk (← call (Ora.a S.key.rho))) [0] (Run.Later.signature S.key)) = .pure True := ok.table ▸ Run.Later.valid S.key [0]
  erw [valid]
  rw [PMF.pure_bind]
  exact congrArg PMF.pure (eq_true ⟨trivial, e₃, e₆, e₁, e₂⟩)
/-- The goal is met on one path of the game on bytes, and not through a ciphertext with two secrets. -/
def WonOnBytes : Prop := ∃ (G : Setup) (K : MoulinHelped.Kem) (g : _) (f : _) (e : _) (l : List (Party G × Bid)) (a : Claim), G.Ok ∧ RealKem.Sized K ∧ K.fail = 0 ∧
  Fits G (2 ^ 128 + 5 * (2 ^ 59 - 3)) ((2 ^ 59 - 3) + G.n) ∧
  ∃ y ∈ (fixed (tableAt g f e 0) ((Model.static fun c => c.T - 1 : Model (onBytes K G)).play G.corrupt fun _ => sending K l)).support,
    ¬ RealKem.Twice K (wire K G) (asRead y.2) ∧ fixed (tableAt g f e 0) ((forged a (RealKem.plain (asRead y.2))).via (oracle (fun _ => []) fun _ => [])) = .pure True
theorem won : WonOnBytes := by
  obtain ⟨S, ok⟩ := plot
  obtain ⟨f, e, tb⟩ := tablePart S.g S.T S.T S.key
  obtain ⟨l, -, h⟩ := stands_at ok (o := tableAt S.g f e) (fun m => let ⟨γ, a, v, q, _, st⟩ := tb m; ⟨γ, a, v, q, st⟩) 32 le_rfl
  obtain ⟨_, a, -, -, mem, -⟩ := tb 0
  obtain ⟨bu, ca, st, tw, -⟩ := (h 0).ends
  refine ⟨Tri, kem, S.g, f, e, l, ⟨S.key, [], blank S.key⟩, trio_ok, kem_sized, MoulinHelped.ByteMove.Wit.plain_fail, tri_fits, _, mem _, tw, ?_⟩
  have no : ¬ Excused (seen (after (tableAt S.g f e 0) l start)) S.key [] := by
    rintro ⟨k, s, ts, sk, -, -, -, sub, big, app⟩
    obtain ⟨j, hj⟩ : s.Nonempty := card_pos.1 (big ▸ (by decide : 0 < 2))
    obtain ⟨i, -, run, o, n, m⟩ := app j (mem_sdiff.2 ⟨hj, notMem_empty _⟩)
    cases ((h 0).marks _ _ _ _ _ m).1
  have acc : fixed Chain.table (KeyOnly.accepts hash 55 (S.key.pk 0) [] (blank S.key)) = .pure True := MoulinHelped.Witness.More.accepted_zero S.key _ [] _ fun _ => rfl
  show fixed _ (Prog.via _ ((Prog.via _ _ : Prog _ _ Prop) >>= _)) = _
  rw [Hop.via_bind, Hop.fixed_bind, Common.via_via, Sessions.fixed_through _ Chain.table _ fun z => by exact congrArg PMF.pure (congrFun ok.table z)]
  erw [acc]
  rw [PMF.pure_bind]
  exact congrArg PMF.pure (eq_true ⟨trivial, st, no, bu, ca⟩)
theorem support' {G : Setup} (o : (z : Octet G) → Octet.Ans G z) (z) : o z ∈ (Octet.law G z).support := by
  rcases z with z | f | x | x
  · cases z <;> exact PMF.mem_support_uniformOfFintype _
  · cases f <;> exact PMF.mem_support_uniformOfFintype _
  · cases x with
    | keyed _ u => cases u <;> exact PMF.mem_support_uniformOfFintype _
    | _ => exact PMF.mem_support_uniformOfFintype _
  · cases x <;> exact PMF.mem_support_uniformOfFintype _
/-- The chance of the goal on bytes is above 0, with no credit for a ciphertext with two secrets. -/
theorem won_chance : ∃ (G : Setup) (K : MoulinHelped.Kem) (A : Threshold.Adversary (onBytes K G) Claim), G.Ok ∧ RealKem.Sized K ∧ K.fail = 0 ∧
    Fits G (2 ^ 128 + 5 * (2 ^ 59 - 3)) ((2 ^ 59 - 3) + G.n) ∧
    0 < (Model.static fun c => c.T - 1 : Model (onBytes K G)).adv (.random (Octet.law G)) G.corrupt
      (fun a g => (forged a (RealKem.plain (asRead g))).via (oracle (fun _ => []) fun _ => [])) A := by
  obtain ⟨G, K, g, f, e, l, a, ok, sz, fl, ft, y, my, -, w⟩ := won
  refine ⟨G, K, fun _ => (fun _ => a) <$> sending K l, ok, sz, fl, ft, ?_⟩
  rw [Model.adv, MoulinHelped.Threshold.pr_lazy]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (Moulin.Base.Four.Wit.Walk.Walk.lazy (support' (tableAt g f e 0)) (MoulinHelped.Witness.walk_of_mem_fixed (tableAt g f e 0) _ ?_) _ nofun)) (PMF.apply_ne_top _ _)
  rw [Hop.fixed_map, Model.game, Hop.fixed_bind]
  refine (PMF.mem_support_map_iff ..).2 ⟨True, (PMF.mem_support_bind_iff ..).2 ⟨(a, y.2), ?_, ?_⟩, by simp⟩
  · rw [Model.play, Hop.fixed_bind] at my ⊢
    obtain ⟨s, ms, my⟩ := (PMF.mem_support_bind_iff ..).1 my
    refine (PMF.mem_support_bind_iff ..).2 ⟨s, ms, ?_⟩
    dsimp only at my ⊢
    rw [MoulinHelped.Threshold.serve_map', Hop.fixed_map]
    exact (PMF.mem_support_map_iff ..).2 ⟨y, my, rfl⟩
  · rw [w]; exact (PMF.mem_support_pure_iff ..).2 rfl
open MoulinHelped.Sessions (holding) in
theorem level_four {G : Setup} {W : Wire G} (w : Log (layered W)) (key : KeyInfo) (msg : Bytes) (bad : ∀ j, w.Corrupt j ↔ j ∈ G.corrupt) (e : Excused w key msg) :
    ∃ k, Stored w k ∧ (k.rho, k.t) = (key.rho, key.t) ∧ (model W).Trivial w w.Approved false (holding G Unit (formOf W).level [k] k) msg 4 := by
  obtain ⟨k, S, ts, s, -, p, p', a, b, c⟩ := e
  have hon (h) (j : Party G) : (model W).Honest w h j ↔ j ∉ G.corrupt := by
    simp [Model.Honest, Log.Party, model, Model.static, bad]
  refine ⟨k, s, Prod.ext p p', ⟨holding G Unit (formOf W).level [k] k, S, msg, .attempts ts⟩, ⟨rfl, rfl⟩, ?_, fun j m u => c j (mem_sdiff.2 ⟨m, (hon _ j).1 u⟩), by simp⟩
  refine b.ge.trans (card_le_card fun j m => mem_filter.2 ⟨?_, ?_⟩)
  · have := a m; simp [Setup.members] at this; simp [holding, this]
  · by_cases x : j ∈ G.corrupt
    · exact .inr fun u => (hon _ j).1 u x
    · exact .inl (c j (mem_sdiff.2 ⟨m, x⟩))
theorem takes_bad (ok : S.Ok) {x : Seat Tri} (h : Sits S 30 j x) {u : Sit → Vals} (own : u j = (S.B 30 j).entry j) (b : Keys.Making.Seen.Bad fun i => cut (8, 16) (u i)) (ar) :
    ∀ z ∈ eval a (x.take j W ar (eval a (x.reads j W (.reply (Keys.Making.tested u))))), z.2.2 = none := by
  obtain ⟨len, hd⟩ := h.later (by decide)
  obtain ⟨bt, wt, le, -⟩ := hd.shows
  have dp : x.proc.depth = 30 := by simp only [Proc.depth, bt, if_true, len]
  obtain ⟨r, list, ow, rd, fit, -⟩ := reads_later x j (listing' u) 30 h.task dp (by decide) (by decide) (le.trans own.symm)
  rw [reply_test] at rd
  have bl : Keys.Making.Seen.Bad r.list := by rw [fit.2.1, funext (list_test _)]; exact b
  erw [rd]
  rw [eval_pure]
  unfold Seat.take; dsimp only
  rw [if_neg (by rw [h.task]; exact Bool.false_ne_true), if_pos ⟨h.live, wt _ rfl⟩, Seat.reply, eval_bind]
  dsimp only
  have drop : ∀ z ∈ eval a x.drop, z.2.2 = none := fun z u => by cases u; rfl
  have two {c : Prop} {d : Decidable c} {p q : Acts Tri (Result Tri)} (u : ∀ z ∈ eval a p, z.2.2 = none) (v : ∀ z ∈ eval a q, z.2.2 = none) :
      ∀ z ∈ eval a (@ite _ c d p q), z.2.2 = none := by split_ifs <;> assumption
  have one {α} {p : Acts Tri α} {f : α → Acts Tri (Result Tri)} (u : ∀ z ∈ eval a (f (eval a p)), z.2.2 = none) : ∀ z ∈ eval a (p >>= f), z.2.2 = none := by rw [eval_bind]; exact u
  refine two drop ?_
  refine two ?_ ?_
  all_goals refine one ?_
  all_goals refine two drop ?_
  all_goals refine one ?_
  all_goals refine two ?_ ?_
  all_goals refine one ?_
  all_goals
    refine one ?_
    rw [eval_via, h.task, h.rid, replied_eq]
    have e := fun w => replied_bad ok hd (fun z => eval a (x.needs j W x.proc.th z)) bl x.share w (handOf tK (F 30) (listing' u) j) 0
    generalize hy : eval _ (Keys.replied ..) = y
    obtain ⟨⟨o, _⟩, _, _⟩ := y
    obtain rfl := (congrArg (·.2.2) hy).symm.trans (e _)
    cases o <;> first | exact drop | (exact fun z u => by cases u; rfl) | exact one (one fun z u => by cases u; rfl)
theorem step_bad (ok : S.Ok) {d : Desk Tri} (h : Desked S 31 j d) {u : Sit → Vals} (own : u j = (S.B 30 j).entry j) (b : Keys.Making.Seen.Bad fun i => cut (8, 16) (u i)) :
    (eval a (d.step j W (.inr (.feed 0 (.reply (Keys.Making.tested u)))))).2.named = [] := by
  obtain ⟨-, -, -, mk, nm⟩ := h
  obtain ⟨x, hx, sit, -⟩ := mk 30 rfl
  have e := takes_bad (a := a) ok sit own b d.armed
  simp only [Desk.step, Desk.give, Option.mem_def.1 hx, Option.elim, eval_bind, eval_pure, Option.any_some, stays sit.task, Bool.false_eq_true, if_false]
  generalize eval a (x.take ..) = z at e
  rcases z with _ | ⟨w, c, y⟩
  · exact nm
  · obtain rfl : y = none := e _ rfl
    exact (List.append_nil _).trans nm
theorem needsTest : NeedsTest := by
  obtain ⟨S, ok⟩ := plot
  obtain ⟨f, e, tb⟩ := tablePart S.g S.T S.T S.key
  obtain ⟨l, -, h⟩ := stands_at ok (o := tableAt S.g f e) (fun m => let ⟨γ, a, v, q, _, st⟩ := tb m; ⟨γ, a, v, q, st⟩) 31 (by decide)
  refine ⟨Tri, kem, S.g, f, e, l, listOf tK (F 30) (S.B 30), start, trio_ok, rfl, rfl, rfl, fun m i => ?_⟩
  obtain ⟨γ, a, v, q, -, st⟩ := tb m
  have dk := (h m).desk i; rw [lvl_out (notMem_empty i)] at dk
  have ends (u : Sit → Vals) : ((after (tableAt S.g f e m) (l ++ [(i, .feed 0 (.reply (Keys.Making.tested u)))]) start).state i).1.1.2 =
      (eval (a i) (((after (tableAt S.g f e m) l start).state i).1.1.2.step i W (.inr (.feed 0 (.reply (Keys.Making.tested u)))))).2 := by
    obtain ⟨x, x', e', -⟩ := st _ i (.inr (.feed 0 (.reply (Keys.Making.tested u)))) (h m).clear (.inr (.inl ⟨_, _, rfl, nofun⟩))
    rw [after_snoc]; dsimp only; rw [e']; dsimp only; rw [update_self]; rfl
  have mine : listOf tK (F 30) (S.B 30) i = (S.B 30 i).entry i := by
    obtain ⟨s, k, e', -⟩ := ok.flies 7 (by omega) i
    have := (ok.late 7 (by omega) i s k e').1 (gate_last ok i e').1.2
    rwa [(gate_last ok i e').1.1] at this
  refine ⟨?_, ⟨_, Run.eval_mem _ _, ?_⟩, fun u own off => ⟨_, Run.eval_mem _ _, (congrArg Desk.named (ends u)).trans (step_bad ok dk (own.trans mine) (bad_of off))⟩, off_some ok i⟩
  · refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
    refine (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
    exact (PMF.mem_support_bind_iff ..).2 ⟨seed, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩
  · obtain ⟨r, nm⟩ := (if_neg (by decide)).mp (steps ok v (q i) (by decide) dk).1.2.2.2.2
    have t : Keys.Making.tested (listOf tK (F 30) (S.B 30)) = replyTo (S.B 30) 30 i := by rw [reply_test, funext (list_test _), tested_cut]
    refine ne_of_eq_of_ne (congrArg Desk.named (ends _)) ?_
    rw [t]; erw [nm]; nofun
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making.Signing
