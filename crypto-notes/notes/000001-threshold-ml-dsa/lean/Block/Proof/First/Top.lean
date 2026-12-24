import Block.Proof.First.Step
import MoulinUnaided.Proof.First.Logs
/-! # From the scheme to the middle game -/
noncomputable section
namespace Block.Middle
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open _root_.Block.Core (Secrets)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {g : Table} {Q : Caps} {bad : ℕ → Prop}

def upEvent : Event (middle g Q) → Event (scheme Q)
  | .step i n x o l => .step i n x o l
  | .corrupt i => .corrupt i
def upLog (w : Log (middle g Q)) : Log (scheme Q) := ⟨w.pub, w.events.map upEvent⟩
theorem agree (w : Log (middle g Q)) : Agree (upLog w) w := by
  have mem (e) : upEvent e ∈ (upLog w).events ↔ e ∈ w.events :=
    List.mem_map_of_injective fun a b h => by cases a <;> cases b <;> cases h <;> rfl
  refine ⟨rfl, rfl, funext fun i => propext (mem (.corrupt i)), ?_, ?_⟩
  · funext i n t; exact propext (exists₂_congr fun o l => mem (.step i n (.inl t) o l))
  · funext i n y; exact propext (exists₃_congr fun x o l => and_congr_left' (mem (.step i n x o l)))
variable (bad) in
def upConfig (c : Config (middle g Q)) : Config (scheme Q) :=
  ⟨upLog c.log, fun i => upMachine bad c.shared.1.2 c.shared.1.1 i (c.state i), up g bad c.shared.1.2 c.shared.1.1 c.shared.2⟩
variable (bad) in
def Holds (c : Config (middle g Q)) : Prop := c.log.Corrupt = bad ∧ PrepFacts bad c.shared.1.2 c.shared.1.1 ∧
  BoardFacts c.shared.1.1 c.shared.2 ∧ ∀ i, ¬ bad i → Facts g c.shared.1.1 i (c.state i)
variable (bad) in
def Keeps (x : Move (scheme Q)) (c : Config (middle g Q)) : Prop :=
  fixed g ((Block.model Q).answer x (upConfig bad c)) =
      (fixed g ((toMiddle g Q x).serve (model g Q).answer c)).map (fun r => (r.1, upConfig bad r.2)) ∧
    ∀ r ∈ (fixed g ((toMiddle g Q x).serve (model g Q).answer c)).support, Holds bad r.2
theorem keeps_pure {x : Move (scheme Q)} {c c' : Config (middle g Q)} {y : x.Reply} (h : Holds bad c')
    (e : fixed g ((Block.model Q).answer x (upConfig bad c)) = .pure (y, upConfig bad c'))
    (e' : fixed g ((toMiddle g Q x).serve (model g Q).answer c) = .pure (y, c')) : Keeps bad x c := by
  rw [Keeps, e, e', PMF.pure_map]
  exact ⟨rfl, fun r hr => by obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h⟩
theorem answer_step {O : Type} {R : O → Type} {S : Scheme τ O R} (M : Model S) (g : (z : O) → R z) (c : Config S) (i n x coin)
    (hc : S.coins = .pure coin) (h : ¬ c.log.Corrupt i ∧ M.allows c.log i n x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i n t)) :
    fixed g (M.answer (.step i n x) c) = (fixed g ((S.step i n x coin (c.state i)).serve (S.link c.log.Corrupt i) c.shared)).map
      fun r => (some r.1.1, ⟨c.log.add (.step i n x r.1.1.1 r.1.1.2), update c.state i r.1.2, r.2⟩) := by
  refine (congrArg (fixed g) (if_pos h)).trans ?_
  show S.coins.bind _ = _
  rw [hc, PMF.pure_bind]
  exact (fixed_bind' g ((S.step i n x coin (c.state i)).serve (S.link c.log.Corrupt i) c.shared) _).trans
    (congrArg (PMF.bind _) (funext fun ⟨⟨_, _⟩, _⟩ => by show PMF.pure _ = PMF.pure _; congr!))
theorem serve_step (i n x c) : (toMiddle g Q (.step i n x)).serve (model g Q).answer c = (model g Q).answer (.step i n x) c :=
  serve_call (model g Q).answer (Move.step (S := middle g Q) i n x) c
theorem serve_ideal (k y c) : (toMiddle g Q (.ideal k y)).serve (model g Q).answer c = (model g Q).answer (.ideal k (.inl y)) c :=
  serve_call (model g Q).answer (Move.ideal (S := middle g Q) k (.inl y)) c
theorem name_grows (b : Prep) (u : Secrets) (sid t N) : Grows b u (b.name Q bad sid t N) u := by
  unfold Prep.name; dsimp only
  split_ifs with h
  · refine ⟨fun s x e => (update_of_ne (fun e' => ?_) ..).trans e, fun _ _ d => ⟨d, rfl, rfl, rfl⟩, rfl, Set.Subset.rfl⟩
    rw [e', h.1] at e; cases e
  · exact .refl
theorem name_same (b : Prep) (sid t N) : (b.name Q bad sid t N).drawn = b.drawn ∧ (b.name Q bad sid t N).fetched = b.fetched := by
  unfold Prep.name; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
theorem name_with (b : Prep) (d sid t N) :
    ({ b with drawn := d } : Prep).name Q bad sid t N = { b.name Q bad sid t N with drawn := d } := by
  have e : ({ b with drawn := d } : Prep).Tossed sid t = b.Tossed sid t := by cases t <;> rfl
  unfold Prep.name; simp only [e]; split_ifs <;> rfl

theorem keeps_step {c : Config (middle g Q)} (H : Holds bad c) (i n x) : Keeps bad (.step i n x) c := by
  obtain ⟨w, st, ⟨b, u⟩, B⟩ := c
  obtain ⟨rfl, P, F, M⟩ := H
  dsimp only at P F M ⊢
  have a := agree w
  have al : (Block.model Q).allows (upLog w) i n x = (model g Q).allows w i n x := by
    simp only [Block.model, model, capped, a.started]
  by_cases h : ¬ w.Corrupt i ∧ (model g Q).allows w i n x ∧ (x.isLeft → ∀ t, ¬ w.Started i n t)
  swap
  · refine keeps_pure (y := none) (c' := ⟨w, st, (b, u), B⟩) ⟨rfl, P, F, M⟩ ?_ ?_
    · exact congrArg (fixed g) (if_neg (by rwa [show (upConfig _ _).log = upLog w from rfl, a.corrupt, a.started, al]))
    · rw [serve_step]; exact congrArg (fixed g) (if_neg h)
  obtain ⟨G, post⟩ := good_step (Q := Q) (n := n) P F (M i h.1) h.1 x
  have e : fixed g ((Block.model Q).answer (.step i n x) (upConfig w.Corrupt ⟨w, st, (b, u), B⟩)) =
      (lawWith (real g Q w.Corrupt i) ((upMachine w.Corrupt u b i (st i)).step i n x) (up g w.Corrupt u b B)).map fun r =>
        (some r.1.1, ⟨(upLog w).add (.step i n x r.1.1.1 r.1.1.2), update (fun j => upMachine w.Corrupt u b j (st j)) i r.1.2, r.2⟩) := by
    rw [answer_step _ g _ i n x () rfl (by rwa [show (upConfig _ _).log = upLog w from rfl, a.corrupt, a.started, al]), ← real_step g Q h.1]
    simp only [upConfig, a.corrupt]
  have e' : fixed g ((toMiddle g Q (.step i n x)).serve (model g Q).answer ⟨w, st, (b, u), B⟩) =
      (lawWith (mid g Q w.Corrupt i) ((st i).step i n x) ((b, u), B)).map fun r =>
        (some (mend g w.Corrupt i r.2 r.1.1.1, r.1.1.2), ⟨w.add (.step i n x (mend g w.Corrupt i r.2 r.1.1.1) r.1.1.2), update st i r.1.2, r.2⟩) := by
    rw [serve_step]
    refine (answer_step (model g Q) g ⟨w, st, (b, u), B⟩ i n x () rfl h).trans ?_
    exact (congrArg (PMF.map _) (mid_step g Q h.1 ..)).trans (PMF.map_comp ..)
  rw [Keeps, e, e', G, PMF.map_comp, PMF.map_comp]
  constructor
  · refine PMF.ext fun y => tsum_congr fun r => ?_
    by_cases hr : r ∈ (lawWith (mid g Q w.Corrupt i) ((st i).step i n x) ((b, u), B)).support
    · obtain ⟨G', o, -⟩ := post r hr
      have : update (fun j => upMachine w.Corrupt u b j (st j)) i (upMachine w.Corrupt r.2.1.2 r.2.1.1 i r.1.2) =
          fun j => upMachine w.Corrupt r.2.1.2 r.2.1.1 j (update st i r.1.2 j) := funext fun j => by
        by_cases e : j = i
        · subst e; rw [update_self, update_self]
        · rw [update_of_ne e, update_of_ne e, G'.machine P (o j e)]
      simp only [comp_apply, conv, this]; rfl
    · rw [(PMF.apply_eq_zero_iff _ _).2 hr, zero_mul, zero_mul]
  · intro y hy
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    obtain ⟨G', o, P', F', M'⟩ := post r hr
    refine ⟨funext fun j => propext ⟨fun h => (List.mem_cons.1 h).resolve_left nofun, List.mem_cons_of_mem _⟩, P', F', fun j hj => ?_⟩
    show Facts g r.2.1.1 j (update st i r.1.2 j)
    by_cases e : j = i
    · subst e; rw [update_self]; exact M'
    · rw [update_of_ne e]; exact G'.facts P (o j e) (M j hj)
theorem keeps_ideal {c : Config (middle g Q)} (H : Holds bad c) (k y) : Keeps bad (.ideal k y) c := by
  obtain ⟨w, st, ⟨b, u⟩, B⟩ := c
  obtain ⟨rfl, P, F, M⟩ := H
  dsimp only at P F M ⊢
  have a := (agree w).corrupt
  have many {X : Type} (μ : PMF X) {r : X → Option ((scheme Q).Ans y)} {z : X → Mid} (H' : ∀ v, Holds w.Corrupt ⟨w, st, z v⟩)
      (h : ∀ i ∈ k, w.Corrupt i) (m : ∀ v i, upMachine w.Corrupt (z v).1.2 (z v).1.1 i (st i) = upMachine w.Corrupt u b i (st i))
      (e : (fixed g ((scheme Q).ideal w.Corrupt k y (up g w.Corrupt u b B))).map (fun x => (some x.1, x.2)) =
        μ.map fun v => (r v, up g w.Corrupt (z v).1.2 (z v).1.1 (z v).2))
      (e' : (fixed g ((middle g Q).ideal w.Corrupt k (.inl y) ((b, u), B))).map (fun x => (some x.1, x.2)) = μ.map fun v => (r v, z v)) :
      Keeps w.Corrupt (.ideal k y) ⟨w, st, (b, u), B⟩ := by
    have a1 : fixed g ((Block.model Q).answer (.ideal k y) (upConfig w.Corrupt ⟨w, st, (b, u), B⟩)) =
        μ.map fun v => (r v, upConfig w.Corrupt ⟨w, st, z v⟩) := by
      refine (congrArg (fixed g) (if_pos (by rwa [show (upConfig _ _).log = upLog w from rfl, a]))).trans ((fixed_map ..).trans ?_)
      have := congrArg (PMF.map fun x => (x.1, (⟨upLog w, fun i => upMachine w.Corrupt u b i (st i), x.2⟩ : Config (scheme Q)))) e
      rw [PMF.map_comp, PMF.map_comp] at this
      simp only [upConfig, m, a]; exact this
    have a2 : fixed g ((toMiddle g Q (.ideal k y)).serve (model g Q).answer ⟨w, st, (b, u), B⟩) = μ.map fun v => (r v, ⟨w, st, z v⟩) := by
      rw [serve_ideal]
      refine (congrArg (fixed g) (if_pos h)).trans ((fixed_map ..).trans ?_)
      have := congrArg (PMF.map fun x => (x.1, (⟨w, st, x.2⟩ : Config (middle g Q)))) e'
      rw [PMF.map_comp, PMF.map_comp] at this; exact this
    rw [Keeps, a1, a2, PMF.map_comp]
    exact ⟨rfl, fun x hx => by obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx; exact H' v⟩
  have one {r : Option ((scheme Q).Ans y)} {z : Mid} (H' : Holds w.Corrupt ⟨w, st, z⟩) (h : ∀ i ∈ k, w.Corrupt i)
      (m : ∀ i, upMachine w.Corrupt z.1.2 z.1.1 i (st i) = upMachine w.Corrupt u b i (st i))
      (e : (fixed g ((scheme Q).ideal w.Corrupt k y (up g w.Corrupt u b B))).map (fun x => (some x.1, x.2)) =
        .pure (r, up g w.Corrupt z.1.2 z.1.1 z.2))
      (e' : (fixed g ((middle g Q).ideal w.Corrupt k (.inl y) ((b, u), B))).map (fun x => (some x.1, x.2)) = .pure (r, z)) :
      Keeps w.Corrupt (.ideal k y) ⟨w, st, (b, u), B⟩ :=
    many (.pure ()) (r := fun _ => r) (z := fun _ => z) (fun _ => H') h (fun _ => m) (by rw [PMF.pure_map]; exact e)
      (by rw [PMF.pure_map]; exact e')
  have H : Holds w.Corrupt ⟨w, st, (b, u), B⟩ := ⟨rfl, P, F, M⟩
  by_cases h : ∀ i ∈ k, w.Corrupt i
  swap
  · refine keeps_pure (y := none) H ?_ ?_
    · exact congrArg (fixed g) (if_neg (by rwa [show (upConfig _ _).log = upLog w from rfl, a]))
    · rw [serve_ideal]; exact congrArg (fixed g) (if_neg h)
  rcases y with (⟨sid, t, N⟩ | ⟨sid, t, new⟩ | sid | sid) | y | y
  · have G := name_grows (Q := Q) (bad := w.Corrupt) b u sid t N
    obtain ⟨d, f⟩ := name_same (Q := Q) (bad := w.Corrupt) b sid t N
    have same (i s n) (h : (i, s, n) ∈ (b.name Q w.Corrupt sid t N).fetched) : (i, s, n) ∈ b.fetched := f ▸ h
    have P' : PrepFacts w.Corrupt u (b.name Q w.Corrupt sid t N) := by
      refine ⟨fun s t' N' e => ?_, fun i s n h => d ▸ P.fetched i s n (same _ _ _ h), fun s f' e => ?_⟩
      · unfold Prep.name at e; dsimp only at e
        split_ifs at e with c
        · by_cases e' : s = sid
          · subst e'; cases (update_self ..).symm.trans e; exact c.2.1
          · exact P.fit _ _ _ ((update_of_ne e' ..).symm.trans e)
        · exact P.fit _ _ _ e
      · obtain ⟨t', N', n', r, y⟩ := P.drawn s f' (d ▸ e)
        exact ⟨t', N', G.named _ _ n', d ▸ r, y⟩
    have upP : (upPrep w.Corrupt u b).name Q w.Corrupt sid t N = upPrep w.Corrupt u (b.name Q w.Corrupt sid t N) := by
      have : (upPrep w.Corrupt u (b.name Q w.Corrupt sid t N)).drawn = (upPrep w.Corrupt u b).drawn := funext fun s => by
        simp only [upPrep, d]
        cases e : b.drawn s with
        | none => rfl
        | some f' => rw [G.lift P (e ▸ rfl)]
      have e : upPrep w.Corrupt u (b.name Q w.Corrupt sid t N) = { b.name Q w.Corrupt sid t N with drawn := (upPrep w.Corrupt u b).drawn } := by
        rw [← this]; rfl
      rw [e]; exact name_with ..
    refine one (r := some ()) (z := ((b.name Q w.Corrupt sid t N, u), B)) ⟨rfl, P', G.boardFacts F, fun i hi => G.facts P (same i) (M i hi)⟩ h
      (fun i => G.machine P (same i)) ?_ ?_
    · simp only [up, G.board P F, ← upP]; cases k <;> exact PMF.pure_map ..
    · cases k <;> exact PMF.pure_map ..
  · refine one (r := some none) H h (fun _ => rfl) ?_ ?_ <;> cases k <;> try exact PMF.pure_map ..
    all_goals
      rename_i i
      have : b.may w.Corrupt i sid t new = none := Option.bind_eq_none_iff.2 fun x _ => if_neg fun c => c.2.1 (h i rfl)
      simp only [up, Prep.answer, show (upPrep w.Corrupt u b).may = b.may from rfl, this]; exact PMF.pure_map ..
  · have c : ¬ ∃ j ∈ k, ¬ w.Corrupt j := fun ⟨j, hj, n⟩ => n (h j hj)
    refine one (r := some ()) H h (fun _ => rfl) ?_ ?_
    all_goals
      simp only [up, Prep.answer, if_neg c]
      exact PMF.pure_map ..
  · by_cases c : b.Tosses Q sid
    · have G (v) := toss_grows (b := b) (u := u) (sid := sid) v
      have hb (v) : upBoard g w.Corrupt u (b.toss sid v) B = upBoard g w.Corrupt u b B := (G v).board P F
      refine many (fixed g (toss sid)) (r := fun v => some (some v)) (z := fun v => ((b.toss sid v, u), B))
        (fun v => ⟨rfl, ⟨P.fit, P.fetched, P.drawn⟩, (G v).boardFacts F, fun i hi => (G v).facts P (fun _ _ => id) (M i hi)⟩) h
        (fun v i => (G v).machine P fun _ _ => id) ?_ ?_
      all_goals
        simp only [up, hb, Prep.answer, show (upPrep w.Corrupt u b).Tosses Q sid = b.Tosses Q sid from rfl, if_pos c, fixed_map, PMF.map_comp]
        rfl
    · refine one (r := some (b.coins.lookup sid)) H h (fun _ => rfl) ?_ ?_
      all_goals
        simp only [up, Prep.answer, show (upPrep w.Corrupt u b).Tosses Q sid = b.Tosses Q sid from rfl, if_neg c]
        exact PMF.pure_map ..
  · refine one (r := some (Act.idle (τ := τ) y)) H h (fun _ => rfl) ?_ ?_
    · cases k with
      | none => exact PMF.pure_map ..
      | some i => exact (congrArg (fun x => PMF.map _ (PMF.pure x)) (if_pos (h i rfl))).trans (PMF.pure_map ..)
    · cases y
      case passes => exact (congrArg (fun x => PMF.map _ (PMF.pure x)) (if_neg fun c => c.1 h)).trans (PMF.pure_map ..)
      all_goals exact (congrArg (fun x => PMF.map _ (PMF.pure x)) (if_pos h)).trans (PMF.pure_map ..)
  · cases y with
    | sum a => exact one (r := some (sum g w.Corrupt u b B a)) H h (fun _ => rfl) (sum_up P F a ▸ PMF.pure_map ..) (PMF.pure_map ..)
    | check a => exact one (r := some (check g w.Corrupt u b B a)) H h (fun _ => rfl) (check_up P F a ▸ PMF.pure_map ..) (PMF.pure_map ..)
    | heads =>
      exact one (r := some B.heads) (z := ((b, u), { B with heads := [] })) ⟨rfl, P, ⟨F.sent, F.vowed, F.counted⟩, M⟩ h
        (fun _ => rfl) (PMF.pure_map ..) (PMF.pure_map ..)
    | offer i σ p =>
      exact one (r := some ()) (z := ((b, u), (B.look w.Corrupt (.offer i σ p)).2)) ⟨rfl, P, ⟨F.sent, F.vowed, F.counted⟩, M⟩ h
        (fun _ => rfl) (PMF.pure_map ..) (PMF.pure_map ..)
theorem keeps {c : Config (middle g Q)} (H : Holds bad c) : ∀ x, Keeps bad x c
  | .oracle z => keeps_pure (y := g z) H rfl rfl
  | .step i n x => keeps_step H i n x
  | .corrupt i => keeps_pure (y := none) H (congrArg PMF.pure (if_neg fun h => h.1))
      ((congrArg (fixed g) (serve_call (model g Q).answer (Move.corrupt (S := middle g Q) i) c)).trans (congrArg PMF.pure (if_neg fun h => h.1)))
  | .ideal k y => keeps_ideal H k y
theorem run_up {α : Type} (p : Prog (Move (scheme Q)) Move.Reply α) {c : Config (middle g Q)} (H : Holds bad c) :
    fixed g (p.serve (Block.model Q).answer (upConfig bad c)) =
      (fixed g ((p.via (toMiddle g Q)).serve (model g Q).answer c)).map fun r => (r.1, upConfig bad r.2) := by
  rw [serve_via]
  induction p generalizing c with
  | ret a => exact (PMF.pure_map (fun r : α × _ => (r.1, upConfig bad r.2)) (a, c)).symm
  | draw q k ih => exact (congrArg q.bind (funext fun b => ih b H)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    obtain ⟨e, s⟩ := keeps H x
    simp only [Prog.serve, fixed_bind', e, PMF.bind_map, PMF.map_bind]
    refine PMF.ext fun y => tsum_congr fun r => ?_
    by_cases hr : r ∈ (fixed g ((toMiddle g Q x).serve (model g Q).answer c)).support
    · exact congrArg (fun z : PMF _ => _ * z y) (ih r.1 (s r hr))
    · rw [(PMF.apply_eq_zero_iff _ _).2 hr, zero_mul, zero_mul]

theorem first : First := fun g Q C A => by
  let w : Log (middle g Q) := ⟨(), C.toList.map .corrupt⟩
  have start (s : Pair) : (⟨⟨(), C.toList.map .corrupt⟩, fun _ => .init, (.empty, s), .init _⟩ : Config (scheme Q)) =
      upConfig w.Corrupt ⟨w, fun _ => .init, (.empty, ⟨s, default, default, 0⟩), .init _⟩ := by
    simp only [upConfig, upLog, w, List.map_map, upMachine, Prep.empty, Set.mem_empty_iff_false, if_false]; rfl
  have H (s : Pair) : Holds w.Corrupt ⟨w, fun _ => .init, (.empty, ⟨s, default, default, 0⟩), .init _⟩ :=
    ⟨rfl, ⟨nofun, nofun, nofun⟩, ⟨nofun, nofun, nofun⟩, fun _ _ => ⟨nofun, nofun, nofun, nofun⟩⟩
  refine ENNReal.tsum_le_tsum fun s => mul_le_mul_right ?_ _
  refine (congrArg (· True) ((fixed_bind' ..).trans (congrArg (PMF.bind · _) ((congrArg (fun c => fixed g (Prog.serve _ _ c))
    (start s)).trans (run_up _ (H s)))))).trans_le ?_
  rw [PMF.bind_map]
  refine le_of_le_of_eq (ENNReal.tsum_le_tsum fun r => mul_le_mul_right ?_ _) (congrArg (· True) (fixed_bind' ..).symm)
  simp only [comp_apply, Model.unanswered, Model.forged, Model.valid, bind, pure, fixed_bind', fixed, PMF.bind_bind, PMF.pure_bind]
  refine ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (ENNReal.tsum_le_tsum fun ok => mul_le_mul_right ?_ _) _
  simp only [PMF.pure_apply]
  split_ifs with p q
  · rfl
  · have := of_eq_true p.symm
    exact absurd (eq_true ⟨⟨this.1.1, (agree r.2.log).protects ⟨rfl, rfl⟩ this.1.2⟩, (agree r.2.log).new ⟨rfl, rfl⟩ this.2⟩).symm q
  all_goals exact zero_le
end Block.Middle
