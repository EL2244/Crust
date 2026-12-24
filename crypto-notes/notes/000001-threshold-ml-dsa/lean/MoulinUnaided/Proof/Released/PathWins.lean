import MoulinUnaided.Proof.Released.PathGame
/-! # The relays reach their goals with late notes -/
noncomputable section
namespace MoulinUnaided.Joined.Late.Witness
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open Moulin.Engine (Crs World Tossed Top Outputs)
open MoulinUnaided.Engine.Witness (relaysAt Used Tosses)
open MoulinUnaided.Layout (kindOf unlisted)
open IdealSigner (Oracle)
open MoulinUnaided.Witness (caps Relay table com request oracle sig0 mem_pure mem_then mem_unif mem_true mem_of_eq party)
open _root_.MoulinUnaided.Joined.Path (pair made loaded keygen sign go round vow str start play_real pos_of fixed_draws fixed_map' still law_still Can At
  Told Fresh clean upto two keyOn Keyed Tried cmd hold bat reheard bump)
variable {α β γ : Type} {h : Answers} {win : Goal (scheme caps) γ}
attribute [local irreducible] Prog.Same handed Engine.crs relaysAt
variable {x : Keying} {msg : Bytes}
/-- The state after the rounds that open the key. -/
def Opened (key : Key) (t : Under caps pair ∅ 2) : Prop := ∃ x f B, key = keyOn x ∧ Keyed f x ∧ Fresh B 16 ∧
    Used t.1 {made} 1 ∧ t.1.runs.length = 2 ∧ t.2.2.length ≤ 1 ∧ ∃ b : Prep, b.named 1 = none ∧ b.count = (1, 0, 0) ∧
      (∀ i, (i, 1, false) ∉ b.fetched) ∧ ∃ (g : Cfg caps) (L : Log (scheme caps)), t.2.1.1 = { g with log := L } ∧ Held g.log L ∧ Quiet L ∧
        ∀ msg, At (cmd x msg) g (upto 1) [(1, 0, .key key), (0, 0, .key key)] (two (Path.held f x 0) (Path.held f x 1)) b B
theorem leads_made : Leads (h := answer caps) (win := win) (session 0 made ⟨0, Witness.key0, 0, 0⟩) start fun r t => r = some () ∧
    Leads (h := answer caps) (win := win) (keygen.via move) t Opened ∧
    Leads (h := answer caps) (win := win) (later keygen).run t fun r t => ∃ key, r = some key ∧ Opened key t := by
  obtain ⟨e, l, w, he, h1, -, hl, u, hw, go⟩ := leads_session (h := answer caps) (win := win) (t := made)
    ⟨fun _ q => by cases q; exact Path.on_eq ▸ le_rfl, trivial⟩ (by simp [Layout.kindOf]) (w₀ := ⟨[], [], [], []⟩) (ts := ∅) (κ := 0)
    ⟨nofun, nofun, nofun, le_rfl⟩ id (fun _ => two_pos) ((Nat.zero_add _).trans_le ((card_le_univ _).trans (by decide)))
  obtain ⟨f, hf, x, K⟩ := Path.keyed ⟨0, Witness.key0, 0, 0⟩ he (h1 rfl)
  refine (go ⟨0, Witness.key0, 0, 0⟩ _ _ [] f two_pos (by rw [Path.task_made]; exact ⟨rfl, by erw [Path.name0]; simp⟩) hf).1.mono ?_
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Path.entered, Path.task_made, show (Cfg.start ∅ caps 0).shared.1.1 = Prep.empty from rfl, Path.name0]
  refine ⟨trivial, both (Path.can_keygen K (Path.one (x := x) []) rfl (N := ⟨0, 0, 0, 0, 0, 0, 0⟩) (by simp) (by simp) rfl
    ⟨⟨funext fun i => ?_, fun _ _ _ => ?_, fun _ _ _ => ?_⟩, rfl, rfl⟩) blind_keygen ?_⟩
  · simp [Log.Corrupt, Cfg.start, clean]
  · simp [Log.Started, Cfg.start, upto]
  · simp [Log.Noted, Cfg.start]
  rintro _ g L ⟨rfl, B, F, A⟩ H q
  refine ⟨x, f, B, rfl, K, F, by simpa [Engine.Task.to] using u, hw.trans (by decide), by simpa [Engine.Task.to] using hl, _, ?_, rfl, fun i => ?_,
    g, L, rfl, H, q (calls_keygen no_sum) fun _ _ _ => by simp [Log.Noted, Cfg.start], fun msg =>
    ⟨⟨A.told.corrupt, fun i n c => (A.told.started i n c).trans (and_congr_right fun q => ?_), A.told.noted⟩, A.state, A.shared⟩⟩
  · simp [Prep.give, Prep.empty]
  · simp [Prep.give, Prep.empty]
  · obtain rfl : n = 0 := by unfold upto at q; split_ifs at q <;> omega
    rfl
theorem leads_opening : Leads (h := answer caps) (win := win) opening start Opened := leads_made.then fun _ _ h => h.2.1
/-- After key generation, the batch on the engine. -/
theorem leads_loaded {key t} (o : Opened key t) : ∃ x, key = keyOn x ∧ ∃ f G X b B live g L w coins, Keyed f x ∧ Tried G X ∧ live 1 0 ∧
      b.named 1 = some (bat x, ⟨0, 0, 0, 0, 0, 0, 0⟩) ∧ b.drawn 1 = some G ∧ (∀ i, (i, 1, false) ∉ b.fetched) ∧ Fresh B 16 ∧ Held g.log L ∧ Quiet L ∧
      (∀ msg, At (cmd x msg) g (upto 1) [(1, 0, .key key), (0, 0, .key key)] (two (Path.held f x 0) (Path.held f x 1)) b B) ∧
      (Leads (h := answer caps) (win := win) (session 2 loaded ⟨1, key, 0, 0⟩) t fun _ z => z = (w, ({ g with log := L }, live), coins)) ∧
      Leads (h := answer caps) (win := win) (batched 2 loaded ⟨1, key, 0, 0⟩) t fun r z =>
        ∃ a, r = some a ∧ a = (G 0).pub 0 ∧ z = (w, ({ g with log := L }, live), coins) := by
  obtain ⟨w₀, ⟨_, live⟩, coins⟩ := t
  obtain ⟨x, f, B, rfl, K, F, u, hw, hc, b, b₁, b₂, b₃, g, L, rfl, H, q, A⟩ := o
  obtain ⟨e, l, w, he, -, h2, -, -, -, go⟩ := leads_session (h := answer caps) (win := win) (t := loaded)
    ⟨nofun, Path.on_eq ▸ Subset.rfl, le_rfl, le_rfl, by decide, by decide⟩
    (by simp [Layout.kindOf]) u nofun nofun (by rw [show w₀.runs.length = 2 from hw]; decide)
  obtain ⟨lv, G, hG, X, Tr⟩ := Path.tried x he (h2 rfl)
  have nm : b.name caps (· ∈ (∅ : Finset ℕ)) 1 (bat x) ⟨0, 0, 0, 0, 0, 0, 0⟩ =
      { b with named := update b.named 1 (some (bat x, ⟨0, 0, 0, 0, 0, 0, 0⟩)), count := (1, 0, 1) } := by
    rw [Prep.name]; simp only [b₂]
    exact if_pos ⟨b₁, ⟨Path.fit0, Subset.rfl, le_rfl⟩, by decide⟩
  have gb : g.shared.1.1 = b := congrArg (·.1.1) (A []).shared
  rw [show w₀.runs.length = 2 from hw] at go
  have go := go ⟨1, keyOn x, 0, 0⟩ { g with log := L } live coins G (Nat.lt_succ_of_le hc)
    (by rw [Path.task_loaded, gb]; exact ⟨b₁, by rw [nm]; simp⟩) hG
  simp only [Path.entered, Path.task_loaded, gb, nm] at go
  let b' : Prep := { b with named := update b.named 1 (some (bat x, ⟨0, 0, 0, 0, 0, 0, 0⟩)), count := (1, 0, 1), drawn := update b.drawn 1 (some G) }
  exact ⟨x, rfl, f, G, X, b', B, _, { g with shared := ((b', 0), g.shared.2) }, L, w, _, K, Tr, by rw [update_self]; exact lv, by simp [b'], by simp [b'],
    b₃, F, H, q, fun msg => ⟨(A msg).told, (A msg).state, congrArg (fun z => ((b', (0 : Pair)), z.2)) (A msg).shared⟩,
    go.1.mono fun _ _ h => h.2, (go.2 rfl (mem_insert_self ..)).mono fun _ _ h => ⟨_, h.1, rfl, h.2⟩⟩
theorem leads_batch {k : Key → Player (answer caps) win α} {P} (fin : ∀ x f G X b B live g L w coins, Keyed f x → Tried G X → live 1 0 →
      b.named 1 = some (bat x, ⟨0, 0, 0, 0, 0, 0, 0⟩) → b.drawn 1 = some G → (∀ i, (i, 1, false) ∉ b.fetched) → Fresh B 16 → Held g.log L → Quiet L →
      (∀ msg, At (cmd x msg) g (upto 1) [(1, 0, .key (keyOn x)), (0, 0, .key (keyOn x))] (two (Path.held f x 0) (Path.held f x 1)) b B) →
      Leads (k (keyOn x)) (w, ({ g with log := L }, live), coins) P) :
    Leads (opening >>= fun key => session 2 loaded ⟨1, key, 0, 0⟩ >>= fun _ => k key) start P := leads_opening.then fun _ _ o => by
  obtain ⟨x, rfl, f, G, X, b, B, live, g, L, w, coins, K, Tr, lv, b₁, b₂, b₃, F, H, q, A, go, -⟩ := leads_loaded (win := win) o
  exact go.then fun _ _ e => e ▸ fin x f G X b B live g L w coins K Tr lv b₁ b₂ b₃ F H q A
/-- The late log, read as a log with the starts and keys of the early one. -/
theorem told {v L k notes} (T : Told (cmd x msg) v k notes) (H : Held v L) : L.Corrupt = clean ∧ (∀ i n c, L.Started i n c ↔ n < k i ∧ c = cmd x msg n) ∧
    ∀ i n y, (∀ z, y ≠ .release z) → (L.Noted i n y ↔ (i, n, y) ∈ notes) :=
  ⟨H.1.symm.trans T.corrupt, H.2.1 ▸ T.started, fun i n y q => (H.2.2.1 i n y q).symm.trans (T.noted ..)⟩
theorem protects {v L k notes} (T : Told (cmd x msg) v k notes) (H : Held v L) (hk : 0 < k 0) (hn : (0, 0, .key (keyOn x)) ∈ notes) (s) :
    (model caps).Protects L s (hold x) ∧ (∀ y c, (model caps).Honest L y c) ∧ ∀ y, (model caps).Line L s (hold x) y → y = hold x := by
  obtain ⟨c, st, no⟩ := told T H
  have hon (y j) : (model caps).Honest L y j := ⟨party.2 trivial, fun q => (c ▸ (party.1 q).1 : clean _)⟩
  have stay {new} : ¬ (model caps).Agreed L s (hold x) new := fun ⟨aux, a⟩ => by
    have no (j n) : ¬ L.Started j n (.reshare (hold x) new aux) := fun e => by
      have := ((st ..).1 e).2; rcases n with _ | _ | _ | n <;> cases this
    cases s
    · obtain ⟨j, _, p⟩ := a; exact let ⟨n, e⟩ := party.1 p; no j n e
    · refine absurd a (not_le.2 ((card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ p => ?_)).trans_lt two_pos))
      exact p.elim (fun p => let ⟨n, e⟩ := party.1 p; no j n e) (· (hon _ _))
  refine ⟨⟨.inr ⟨0, mem_insert_self .., party.2 ⟨0, _, (st ..).2 ⟨hk, rfl⟩, (no _ _ _ (by nofun)).2 hn⟩⟩, fun y r => ?_⟩, hon, fun y l => ?_⟩
  · obtain rfl : y = hold x := by
      induction r with
      | first => rfl
      | next _ a ih => exact absurd (ih ▸ a) stay
    exact Path.bears fun j p => p (hon _ _)
  · induction l with
    | first => rfl
    | next _ a _ _ ih => exact absurd (ih ▸ a) stay
theorem wins {g : Cfg caps} {L k notes} (T : Told (cmd x msg) g.log k notes) (H : Held g.log L) (q : Quiet L) (hk : 0 < k 0)
    (hn : (0, 0, .key (keyOn x)) ∈ notes) : True ∈ (fixed table ((model caps).unreleased 4 ⟨hold x, msg, sig0 0⟩ { g with log := L })).support := by
  obtain ⟨p, hon, line⟩ := protects T H hk hn true
  refine mem_then True (mem_then True (mem_of_eq (Path.fixed_verify _ 0)) (mem_true ⟨trivial, p⟩)) (mem_true ⟨trivial, fun μ y l ⟨r, _, e, _⟩ => ?_⟩)
  obtain rfl := line y l
  exact absurd e (not_le.2 (Path.bears fun j u => u.elim (fun u => let ⟨n, _, u⟩ := party.1 u; q _ _ _ u) (· (hon _ _))).1)
theorem can_bet {live} (c : Cfg caps) : Can live (bet (keyOn x) msg) c fun a c' => a = sig0 0 ∧ c' = c := (Path.can_oracle _).then (by
  rintro _ _ ⟨rfl, rfl⟩
  refine (Path.can_plain (p := digest (fun y => call (Oracle.hash y)) _ _) (fun _ _ => trivial) _).then ?_; rintro _ _ ⟨-, rfl⟩
  refine (Path.can_oracle _).then ?_; rintro _ c ⟨rfl, rfl⟩
  exact .pure ⟨rfl, rfl⟩)
theorem forges : Forges := fun msg => by
  refine ⟨meets (by decide) fun c a b W e => Prog.Calls.bind_le (calls_opening W e) (fun _ => Prog.Calls.bind_le (move_calls (calls_bet W ..))
    (fun _ => Prog.Calls.pure _ 0) le_rfl) (by omega), chance_pos (h := answer caps) (win := (model caps).unreleased 4) (leads_opening.then ?_)⟩
  rintro _ ⟨w, ⟨_, live⟩, coins⟩ ⟨x, f, B, rfl, -, -, -, -, -, b, -, -, -, g, L, rfl, H, q, A⟩
  refine (leads (can_bet g) (blind_bet _ _) H w coins).then ?_
  rintro _ _ ⟨_, L', ⟨rfl, rfl⟩, H', q', rfl⟩
  exact ⟨_, mem_pure _, wins (A msg).told H' (q' (calls_bet no_sum ..) q) one_pos (by simp)⟩
theorem mem_notes {w : Log (scheme caps)} {i n y} : y ∈ w.notes i n ↔ w.Noted i n y := by
  rw [Log.notes, List.mem_flatMap]
  constructor
  · rintro ⟨_ | _, q, m⟩
    · dsimp only at m; split_ifs at m with e
      · obtain ⟨rfl, rfl⟩ := e; exact ⟨_, _, _, q, m⟩
      · cases m
    · cases m
  · rintro ⟨x, o, n, q, m⟩; exact ⟨_, q, by simpa using m⟩
theorem mem_each {f : α → Prog Oracle Oracle.Answer Prop} {φ : α → Prop} (l : List α) (u : ∀ y ∈ l, φ y ∈ (fixed table (f y)).support) :
    l.map φ ∈ (fixed table (l.mapM f)).support := by
  induction l with
  | nil => exact mem_pure _
  | cons y l ih =>
    rw [List.mapM_cons]
    exact mem_then _ (u y List.mem_cons_self) (mem_then _ (ih fun y m => u y (List.mem_cons_of_mem _ m)) (mem_pure _))
theorem delivers : Delivers := fun msg => chance_pos (.map (leads_made.then (by
  rintro _ _ ⟨rfl, -, h⟩
  refine Leads.goes h fun _ _ o => ?_
  obtain ⟨x, rfl, f, G, X, b, B, live, g, L, w, coins, K, Tr, lv, b₁, b₂, b₃, F, H, -, A, -, go⟩ := leads_loaded (win := Path.built) o
  refine Leads.goes go ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine Leads.goes (stops (Path.can_sign msg K Tr lv b₁ b₂ b₃ F (A msg) (by simp)) (blind_sign ..) H w coins) ?_
  rintro _ _ ⟨c, L, ⟨⟨k, T⟩, sid, a, k', pub, W, Z, e, on', all⟩, H, -, rfl⟩
  refine ⟨_, mem_pure _, ?_⟩
  obtain ⟨co, st, no⟩ := told T H
  have cl (y : ℕ) : L.Clean y := ⟨party.2 trivial, fun q => (co ▸ party.1 q : clean _)⟩
  have lv : (model caps).Live L true ⟨hold x, 0, 3⟩ (request (keyOn x) msg) := by
    refine ⟨co ▸ id, (st ..).2 ⟨show 3 < 4 by decide, rfl⟩, ⟨Subset.rfl, le_rfl, fun y hy _ => ?_, .inl rfl⟩,
      Path.bears fun y p => p (cl y), (protects T H (by decide) (by simp) _).1, .first⟩
    have hy : y = 0 ∨ y = 1 := by simpa [request] using hy
    refine ⟨.inr (party.2 ⟨0, _, .inl ((st ..).2 ⟨by rcases hy with rfl | rfl <;> decide, rfl⟩),
      (no _ _ _ (by nofun)).2 (by rcases hy with rfl | rfl <;> simp [request])⟩), fun p => ?_,
      party.2 ⟨2, (st ..).2 ⟨by rcases hy with rfl | rfl <;> decide, rfl⟩⟩, nofun⟩
    obtain ⟨n, p⟩ := party.1 p; simpa using (no _ _ _ (by nofun)).1 p
  refine mem_then True (mem_then True (mem_then _ (mem_each (φ := (· = .signature (sig0 k))) _ fun y m => ?_)
    (mem_true ⟨_, List.mem_map.2 ⟨_, mem_notes.2 ((no _ _ _ (by nofun)).2 List.mem_cons_self), rfl⟩, rfl⟩)) (mem_true ⟨lv, trivial⟩))
    (mem_true ⟨trivial, sid, a, k', pub, W, Z, e, H.2.2.2 _ _ on', fun i hi _ => co ▸ all i hi (T.corrupt ▸ id)⟩)
  by_cases q : ∀ z, y ≠ .release z
  · obtain rfl : y = .signature (sig0 k) := by simpa using (no _ _ _ q).1 (mem_notes.1 m)
    rw [eq_true rfl]; exact mem_of_eq (Path.fixed_verify _ k)
  · push Not at q; obtain ⟨z, rfl⟩ := q
    exact (PMF.mem_support_pure_iff ..).2 (eq_false nofun))))

/-! ## Rounds 1 to 3 -/
theorem can_acts {live i k notes m m' b B a v l y} {c : Cfg caps} (A : At (cmd x msg) c k notes m b B)
    (hy : ∀ t, y = .inl t → t = cmd x msg 2 ∧ 2 = k i) (ho : Open caps live (.step i 2 y)) (u : ∀ B, Path.Sends i ((m i).step i 2 y) b b B none l m' a v) :
    Can live (acts i y) c fun r c' => r = true ∧
      At (cmd x msg) c' (bump k i y) (l.map (i, 2, ·) ++ notes) (update m i m') b (reheard (B.act clean i (.send a v)).2 []) := by
  obtain ⟨z, e⟩ := u (reheard B [])
  refine (Path.can_look A _).then fun _ _ ⟨_, A⟩ => (Path.can_go (Path.one msg) A hy ho e).then fun _ _ ⟨_, A⟩ =>
    (Path.can_look A _).then fun _ _ ⟨q, A⟩ => .pure ⟨?_, A⟩
  rw [q]; simp [Board.look, Board.act]
theorem can_halt {f g : ℕ → Fetched} {X : Batch} (K : Keyed f x) (T : Tried g X) {live : Lives} (hl : live 1 0) {c : Cfg caps} {b : Prep} {N B notes}
    (hn : b.named 1 = some (bat x, N)) (hd : b.drawn 1 = some g) (hf : ∀ i, (i, 1, false) ∉ b.fetched) (F : Fresh B 16)
    (A : At (cmd x msg) c (upto 1) notes (two (Path.held f x 0) (Path.held f x 1)) b B) :
    Can live (halt (keyOn x) msg) c fun a c' => a = ⟨hold x, msg, sig0 0⟩ ∧
      Told (cmd x msg) c'.log (upto 3) ((1, 2, .release []) :: (0, 2, .release []) :: notes) := by
  open _root_.MoulinUnaided.Joined.Path in
  let y := X.tries 0; let ρ := Size.small.row; let pub := (g 0).pub 0
  have l₀ : (g 0).lifted true .small 0 = (-liftVec Size.small.lift₁ pub.1 0, -liftVec Size.small.lift₂ pub.2 0) := by
    rw [Fetched.lifted, T.nonce.1, (T.rest 0 (by omega)).1]; exact Prod.ext (liftVec_neg ..) (liftVec_neg ..)
  have l₁ : (g 1).lifted false .small 0 = 0 := by
    rw [Fetched.lifted, T.nonce.2, (T.rest 1 le_rfl).1]
    exact Prod.ext (funext fun _ => Witness.lift_zero _) (funext fun _ => Witness.lift_zero _)
  let W : Fin 768 → Fp := packed 0 ((g 0).lifted true .small 0)
  have hW : unpack W + pubDigits .small 0 pub = 0 := by
    simp only [W, packed, l₀, unpack_pack, pubDigits, app_zero', zero_add]; exact phase_neg _
  have mw : ((g 0).batch.2.2 0).2.2 + ((g 1).batch.2.2 0).2.2 = y.mw := congrArg (·.2.2) T.first
  refine .bind ((two_round (a := none) (one msg) A F nofun
    (fun B _ => b₀ (N := N) 0 b (by simp [Prep.may, hn, hf, clean, Task.S]) hd B)
    (fun B _ => b₀ (N := N) (g := g) 1 _ (by simp [Prep.may, Prep.give, hn, hf, clean, Task.S]) (by simp [Prep.give]) B) (pair1 _ _) rfl
    (fun t e => by cases e; exact ⟨rfl, rfl, rfl⟩) fun _ => trivial).then ?_)
  rintro _ c ⟨rfl, B, F, A⟩
  rw [bump_two] at A
  rw [first_0, first_1, (K.wide 0 (by omega)).2, (K.wide 1 le_rfl).2]
  generalize e : (g 0).batch.first _ _ + (g 1).batch.first _ _ = d
  have hD : d .load = x.M - X.M := by
    simp only [← e, BatchShare.first, Pi.add_apply, Field.of_self, Field.of_ne (show Field.load ≠ .dw by decide), add_zero]
    rw [← add_sub_add_comm, ← add_smul, weights, one_smul, T.load]
  have hw : d .dw 0 = W - y.mw := by
    simp only [← e, BatchShare.first, Pi.add_apply, Field.of_self, Field.of_ne (show Field.dw ≠ .load by decide), zero_add, l₁,
      Witness.packed_zero]
    rw [← mw]; abel
  dsimp only
  generalize d .load = D at hD
  generalize d .dw = dw at hw
  refine (two_vow (one msg) A F (b₁ D dw 0 _) (b₁ D dw 1 _) (b₂ _) (b₂ _) (pair1 _ _) rfl rfl (by
    rw [← BatchShare.check_add, BatchShare.check, Prod.snd_add, Prod.fst_add, T.rows]
    refine (Batch.check_total X ρ D).trans (sum_eq_zero fun j _ => ?_)
    simp [keyError, hD, K.key, K.tag])).then ?_
  rintro _ c ⟨B, p, F, A⟩
  refine (two_both (one msg) A F p (b₃ D dw (.inl rfl) _) (b₃ D dw (.inr rfl) _)).then ?_
  rintro _ c ⟨B, F, A⟩
  refine .pure ((can_acts A (fun t e => by cases e; exact ⟨rfl, rfl⟩) (by exact hl) fun B => by rw [two_zero]; exact o₀ D dw msg 0 _ B).then ?_)
  rintro _ c ⟨rfl, A⟩
  refine (can_acts A (fun t e => by cases e; exact ⟨rfl, rfl⟩) (by exact hl) fun B => by rw [update_of_ne one_ne_zero, two_one]; exact o₀ D dw msg 1 _ B).then ?_
  rintro _ c ⟨rfl, A⟩
  rw [two_set, bump_two] at A
  generalize hv : Field.W.of ((tr g x 0).openW _ _) = v at A
  generalize hv' : Field.W.of ((tr g x 1).openW _ _) = v' at A
  generalize hB : reheard _ [] = B' at A
  have fr (j) := (F (spot D dw msg x []) j (show 18 ≤ 25 by decide)).1
  have s : B'.sent = put (put B.sent (spot D dw msg x []) 0 v) (spot D dw msg x []) 1 v' := by
    have s₀ : (B.act clean 0 (.send (spot D dw msg x []) v)).2.sent = put B.sent (spot D dw msg x []) 0 v :=
      if_pos ⟨(pair1 _ _).member (by simp), fr 0⟩
    rw [← hB, ← s₀]; exact if_pos ⟨(pair1 _ _).member (by simp), (congrFun₂ s₀ _ _).trans (by simp [Middle.put_apply, fr 1])⟩
  have F' : Fresh B' 26 := fun a j ha => by
    have ne : a ≠ spot D dw msg x [] := fun e => by rw [e] at ha; exact absurd ha (show ¬ 26 ≤ 25 by decide)
    exact ⟨by simp [s, Middle.put_apply, ne, (F a j (by omega)).1], hB ▸ (F a j (by omega)).2⟩
  have eW : (tr g x 0).openW ((bat x).first 0) (dw 0) + (tr g x 1).openW ((bat x).first 1) (dw 0) = W := by
    simp only [Attempt.openW, Fetched.attempt, first_0, first_1, hw, if_true, Bool.false_eq_true, if_false, ← mw]; abel
  have sum : (B'.look clean (.sum (spot D dw msg x []))).1 = some (Field.W.of W) := by
    rw [← eW, Field.of_add, hv, hv']
    simp [Board.look, Channels.total, s, show (spot D dw msg x []).2 = {0, 1} from rfl, honest_eq, Middle.put_apply]
  refine .bind ((can_look A _ (by erw [sum]; exact nofun)).then ?_)
  rintro _ c ⟨rfl, A⟩
  erw [sum]
  simp only [Option.join, Option.bind, id, Option.getD, Field.of_self]
  refine (two_round (a := none) (one msg) A F' nofun (fun B _ => o₁ D dw msg 0 _ B W hW)
    (fun B _ => o₁ D dw msg 1 _ B W (by rw [← hW]; exact congrArg (unpack W + pubDigits _ _ ·) T.pub)) (pair1 _ _) rfl nofun fun _ => trivial).then ?_
  rintro _ c ⟨rfl, B, F, A⟩
  refine (can_acts (y := .inr _) A nofun trivial fun B => by rw [two_zero]; exact o₂ D dw msg 0 _ B _ _ _).then ?_
  rintro _ c ⟨rfl, A⟩
  refine (can_acts (y := .inr _) A nofun trivial fun B => by rw [update_of_ne one_ne_zero, two_one]; exact o₂ D dw msg 1 _ B _ _ _).then ?_
  rintro _ c ⟨rfl, A⟩
  refine .pure ((can_bet c).then ?_)
  rintro _ _ ⟨rfl, rfl⟩
  exact .pure ⟨rfl, A.told⟩
end MoulinUnaided.Joined.Late.Witness
