import SeedEngine.Proof.Game.MidRoundVal
import SeedEngine.Proof.Game.MidRoundTree
/-! The round in the middle game, as one equation. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {i : G.H} {n : ℕ} {h : Past G} {B : G.Record} {T : G.Track}

variable {y : G.Entry}

theorem At.joined (c : At X M m Γ i n h B T y) : B.Joined := c.run.joined (.inr rfl)

theorem At.stage (c : At X M m Γ i n h B T y) (le : h.v.len ≤ h.P.span) : h.v.len ≤ B.stage := by
  have := (c.run.main c.hp).1
  rw [c.name.stage.1] at this; omega

theorem At.round_le (c : At X M m Γ i n h B T y) {p : G.Place} (hw : h.P.when (.prog p) = h.v.len + 1) :
    h.P.round p = h.v.len + 1 ∧ h.P.round p ≤ B.stage + 1 := by
  have e := when_prog (P := h.P) (p := p) (by omega)
  have d := (c.good.shape.places p).2
  have := c.stage (by omega)
  omega

theorem At.fair_show (c : At X M m Γ i n h B T y) : Fair M m.2.1 (.inl (.inr (.show h.rid (rShow m i h T)))) := by
  intro B' e p hp
  obtain rfl := Option.some.inj (c.hB.symm.trans e)
  rw [c.req]
  obtain ⟨⟨-, -, -, k⟩, nm⟩ := (mem_filter.1 hp).2
  rcases k with k | ⟨-, ⟨S, φ, w, k⟩ | ⟨how, S, φ, k⟩⟩
  · exact .inl k
  · exact absurd (by simp only [Program.Matched, k]) nm
  · cases how with
    | fixed => exact .inl ⟨S, φ, k⟩
    | covered => exact absurd (by simp only [Program.Matched, k]) nm
    | bare => exact .inr ⟨S, φ, k⟩

/-- The run of the functionality does not read the default of private values. -/
theorem At.run_priv (c : At X M m Γ i n h B T y) (t : G.Sets → G.Stream) (x x' : G.Priv) : B.run t x = B.run t x' := by
  have hP : B.req.prog.Shape X := by rw [c.req]; exact c.good.shape
  refine (TiedHand.refl hP none _).run (fun p j a e hr hj => ?_) _ _
  have f := (hP.places p).1
  simp only [Program.Fitted, hr] at f
  simp only [Program.truth, hr, privs_eq c.joined (hP.preparers.1 f.2) (fun k => hj (c.ok.within k)) x x']

theorem At.show_eq (c : At X M m Γ i n h B T y) : showF M m.2.1.F h.rid (rShow m i h T) = rA m i h B T := by
  funext p
  unfold rA
  split_ifs with hp
  · obtain ⟨⟨he, -, -, k⟩, -⟩ := (mem_filter.1 hp).2
    have o : ∃ how, h.P.Opens p how := by
      rcases c.fair_show B c.hB p hp with k | k <;> rw [c.req] at k <;> exact ⟨_, k⟩
    have e (a b d) : B.req.prog.truth a b d p = h.P.truth a b d p := by rw [c.req]
    rw [showF_eq c.hB c.joined c.name.one hp (by rw [c.req]; exact (c.round_le he.1).2) (by rw [c.req]; exact .inr o),
      c.run_priv _ _ h.L.priv, e]
    exact (TiedHand.refl c.good.shape none _).truth_checked (.inr o) _ _ _
  · exact showF_not hp

theorem seen_len (v : G.View) : v.seen.length = v.len := by simp [View.seen, View.len]

theorem At.kside (c : At X M m Γ i n h B T y) : m.2.1.kside.isSome := by
  rw [c.hs.base.known.2, Option.isSome_map]; exact c.run.honest.2.1

theorem At.first (c : At X M m Γ i n h B T y) : B.first = none :=
  c.hs.not_first c.hh c.hp (by rw [c.sent]; exact c.lt.le) c.hB

theorem At.fair_reveal (c : At X M m Γ i n h B T y) :
    Fair M m.2.1 (.inr (.reveal h.rid (rWant m i h T) h.v.seen 0 (rAsk m i h T))) := by
  refine .inr ⟨B, c.hB, c.joined, c.name.one, c.kside, c.first, ?_, fun x hx => ?_, fun p hp => ?_⟩ <;> rw [c.req]
  · exact c.run.clear c.hp
  · obtain ⟨rec, hw, want⟩ := (mem_filter.1 hx).2
    have hw' : h.P.when x = h.v.len + 1 := hw.elim (·.1) (·.1)
    refine ⟨c.unlogged (.inl hx), ?_, by rw [seen_len]; exact hw'.le, ?_, ?_⟩
    · cases x with
      | prog p => exact want.1
      | _ => exact rec
    · rintro r t rfl
      rw [seen_len, ← hw']
      simp only [Program.when] at hw' ⊢
      split_ifs at hw' ⊢
      rfl
    · rintro p rfl ho
      have sp := c.name.spoil
      cases e : T.spoil with
      | none => rw [e] at sp; rw [sp.2.1] at ho; cases ho
      | some W => have := want.2; rw [e] at this; exact this
  · obtain ⟨⟨he, sp, rc, k⟩, mt⟩ := (mem_filter.1 hp).2
    have lo : h.P.Loose p ∨ h.P.Opens p .covered := by
      rcases k with ⟨S, φ, k⟩ | ⟨-, k | ⟨how, S, φ, k⟩⟩
      · simp only [Program.Matched, k] at mt
      · exact .inl k
      · cases how with
        | covered => exact .inr ⟨S, φ, k⟩
        | _ => simp only [Program.Matched, k] at mt
    have sp' := c.name.spoil
    rw [sp] at sp'
    refine ⟨mem_filter.2 ⟨mem_univ _, ⟨by rw [he.1]; omega, ?_, ?_, ?_, Pack.prog_not_bundle p⟩, .inl he, mt, by rw [sp]; exact rc⟩, lo,
      (c.round_le he.1).2, sp'.1⟩
    · rintro ⟨p', S, a, w, q, b, e, k⟩
      cases e
      rcases lo with ⟨_, _, _, k'⟩ | ⟨_, _, k'⟩ <;> rw [k] at k' <;> cases k'
    · rintro ⟨p', e, ⟨j, a, k⟩ | ⟨j, a, k, -⟩⟩ <;> cases e <;>
        rcases lo with ⟨_, _, _, k'⟩ | ⟨_, _, k'⟩ <;> rw [k] at k' <;> cases k'
    · intro j e
      rcases lo with ⟨_, _, _, k'⟩ | ⟨_, _, k'⟩ <;> simp only [Program.owner, k'] at e <;> cases e

theorem At.reveal_eq (c : At X M m Γ i n h B T y) : revealed m.2.1 h.rid (rWant m i h T) h.v.seen 0 = rU m i h B T := by
  funext x
  unfold rU
  split_ifs with hx
  · rw [revealed_eq c.hB c.name.one hx, c.req]
    obtain ⟨-, hw, -⟩ := (mem_filter.1 hx).2
    cases ho : h.P.owner x with
    | none => rw [actual_none ho, actual_none ho]
    | some j =>
      obtain rfl : j = i := by
        rcases hw with he | he
        · rw [owner_of_ends he.2] at ho; cases ho
        · exact Option.some.inj (ho.symm.trans he.2)
      rw [actual_some ho, actual_some ho]
      simp only [privs, Record.privs, c.run.record.2.2.1, Option.getD_some]
  · exact revealed_not hx _ _

theorem At.extend (c : At X M m Γ i n h B T y) (le : h.v.len ≤ h.P.depth) :
    B.extend i (h.v.len + 1) (h.P.replies h.v.seen) = h.P.replies h.v.seen := by
  funext p
  unfold Record.extend
  rw [c.req]
  split_ifs with e
  · rfl
  · replace e : ¬ h.P.round p + 1 = h.v.len + 1 := e
    have late : h.v.len < h.P.round p → h.P.when (.prog p) ≠ 0 → h.P.replies h.v.seen p = 0 := fun lt ne => by
      simp only [Program.replies, Program.reply, when_prog ne, Seen.step]
      rw [if_neg (by omega), List.getElem?_eq_none (by rw [seen_len]; omega)]; rfl
    have idle : ∀ v : G.Seen, h.P.when (.prog p) = 0 → h.P.replies v p = 0 := fun v z => by
      simp only [Program.replies, Program.reply, z, Seen.step]; rfl
    rw [Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos h.v.len with z | pos
    · rw [z, c.name.unborn]
      by_cases w : h.P.when (.prog p) = 0
      · exact (idle _ w).symm
      · exact (late (by omega) w).symm
    · rw [c.run.given c.hp _ pos c.sent.ge (by omega), Option.getD_some]
      by_cases w : h.P.when (.prog p) = 0
      · rw [idle _ w, idle _ w]
      · rcases Nat.lt_or_ge h.v.len (h.P.round p) with lt | ge
        · rw [late lt w]
          simp only [Program.replies, Program.reply, when_prog w, Seen.step]
          rw [if_neg (by omega), List.getElem?_eq_none (by
            rw [seen_len]; show (h.v.upto _).len ≤ _; rw [upto_len_le _ (by omega)]; omega)]; rfl
        · exact (Agree.upto h.v (h.v.len - 1)).replies_at (by omega)

theorem At.part_when (c : At X M m Γ i n h B T y) {k : ℕ} (hk : k < rCount i h) :
    rDeals i h ∧ ∃ e : k < parts G.deep, h.P.when (.part i ⟨k, e⟩) = h.v.len + 1 := by
  unfold rCount at hk
  split_ifs at hk with d
  · have le := (c.good.shape.dealers i d.2).2.2.1
    have : parts (h.P.layers i) ≤ parts G.deep := Nat.div_le_div_right (Nat.mul_le_mul le (by omega))
    exact ⟨d, by omega, by simp only [Program.when]; rw [if_pos ⟨d.2, hk⟩, d.1]⟩
  · omega

theorem At.mine_part (c : At X M m Γ i n h B T y) (hi : i ∈ G.plus.1) {k : ℕ} (hk : k < rCount i h) (z : ℕ → G.K.Λ) :
    (rMine m i h T z).part i k = rPart m i h B k z := by
  obtain ⟨-, e, w⟩ := c.part_when hk
  have sp := c.hs.spread_plus c.ok c.hX c.hB c.hT
  rw [c.req] at sp
  simp only [rPart, Msg.part, dif_pos e, rMine, dif_pos (Nonempty.intro h.L.priv)]
  rw [listed_eq c.good.shape sp hi (by rw [w]; omega) rfl]
  rfl

theorem At.tree (c : At X M m Γ i n h B T y) (hit : Bool → Prop) (u' : G.Msg) (w : G.Replies) (hi : i ∉ G.plus.1) {k : ℕ}
    (hk : k < rCount i h) (z : ℕ → G.K.Λ) :
    let V : Vault G := { m.2.1.shown h.rid (rWant m i h T) h.v.seen 0 (rAsk m i h T) (rU m i h B T) hit with
      F := rFunc m i n h B T y u' w }
    (revealed V h.rid (partSpot i k) h.v.seen z).part i k = rPart m i h B k z ∧
      ∀ z' pt, Fair M (V.parts h.rid i h.v.seen k z' pt) (.inr (.reveal h.rid (partSpot i k) h.v.seen z ∅)) := by
  intro V
  obtain ⟨d, e, hw⟩ := c.part_when hk
  obtain ⟨-, req, -, -, pr, -, -, -, fi⟩ := rEnter_same (m := m) (i := i) (h := h) (B := B) (T := T) (y := y) (u' := u') (w := w)
  have hB : V.F.records h.rid = some (rEnter m i h B T y u' w).2 := (rFunc_records c.hB _).trans (if_pos rfl)
  have one : ∃ j x, (rEnter m i h B T y u' w).2.priv j = some x := by rw [pr]; exact c.name.one
  refine ⟨?_, fun z' pt => .inr ⟨_, hB, ?_, one, c.kside, fi.trans c.first, ?_, fun x hx => ?_, fun p hp => nomatch hp⟩⟩
  · have wd : V.world h.rid (rEnter m i h B T y u' w).2 = m.2.1.world h.rid B :=
      (new_world (n := n) (hit := hit) (y := y) (u' := u') (w := w) (z := z) (pt := fun _ => 0) (Tp := m.2.2) _ _).trans
        (rEnter_world _ _)
    simp only [rPart, Msg.part, dif_pos e]
    rw [revealed_eq hB one (mem_filter.2 ⟨mem_univ _, _, rfl, rfl⟩), req, c.req, wd, actual_some (j := i) rfl]
    rfl
  · unfold Record.Joined; rw [req, pr]; exact c.joined
  · rw [req, c.req]; exact c.run.clear c.hp
  · obtain ⟨k', rfl, rfl⟩ := (mem_filter.1 hx).2
    rw [req, c.req]
    refine ⟨?_, ⟨by rw [hw]; omega, ?_, ?_, ?_, not_bundle_of_owner (P := h.P) rfl⟩, by rw [seen_len]; exact hw.le,
      fun _ _ q => (nomatch q), fun _ q => nomatch q⟩
    · show update (update m.2.1.log h.rid _) h.rid _ h.rid _ = _
      have : Spot.part i k' ∉ rWant m i h T := fun a => (mem_filter.1 a).2.2.2
      simp only [update_self, lt_irrefl, false_and, and_false, if_false, V, Vault.shown, if_neg this]
      exact c.unlogged (.inr ⟨k', rfl, hk⟩)
    · rintro ⟨_, _, _, _, _, _, q, -⟩; cases q
    · rintro ⟨_, q, -⟩; cases q
    · intro j q; cases q; exact hi

/-- The round with its values named. -/
theorem sendsRound_eq : sendsRound₀ m.1 i n (copy h.L) T = (do
    let las ← adv .points
    let a ← adv (.show h.rid (rShow m i h T))
    let u ← help (.reveal h.rid (rWant m i h T) h.v.seen 0 (rAsk m i h T))
    let u' ← sample (unif G.Msg)
    let κ := h.P.offset T (m.1.table h.P) las h.v
    let b ← adv (.enter i n (h.P.replies h.v.seen) fun p => if rEnds m i h (.prog p) then
      κ (.prog p) + ((T.spoil.map fun W => h.P.summed W.1 (h.P.replies h.v.seen) p -
        h.P.summed W.1 (h.P.run W.1 W.2 T.named T.stage) p).getD 0) else u' (.prog p))
    let g ← grow (fun c => adv (.hash c)) h.v.now i (fun k z => if i ∈ G.plus.1 then pure ((rMine m i h T z).part i k)
      else (·.part i k) <$> help (.reveal h.rid (partSpot i k) h.v.seen z ∅)) (rCount i h)
    pure (rFill i h (rMsg m i h T las κ (rTau h T a u u') u' b) g.2.2,
      { T with record := rRecord m i h T (rTau h T a u u') (rFill i h (rMsg m i h T las κ (rTau h T a u u') u' b) g.2.2) })) := by
  unfold sendsRound₀ rRecord rFill rMsg rCount rShow rWant rAsk rAsks
  unfold rEnds rDeals
  dsimp only
  congr!

theorem At.enter (c : At X M m Γ i n h B T y) (hit : Bool → Prop) (u' : G.Msg) {β : Type} (k : G.Replies → Plays G β) :
    lawWith (inner X M true) (adv (.enter i n (h.P.replies h.v.seen) (rOffset m i h T u')) >>= k)
      (m.2.1.shown h.rid (rWant m i h T) h.v.seen 0 (rAsk m i h T) (rU m i h B T) hit, m.2.2) =
    (unif G.Replies).bind fun w => lawWith (inner X M true) (k (rEnter m i h B T y u' w).1)
      ({ m.2.1.shown h.rid (rWant m i h T) h.v.seen 0 (rAsk m i h T) (rU m i h B T) hit with
        F := rFunc m i n h B T y u' w }, m.2.2) := by
  have ct := c.run.count
  rw [if_pos rfl] at ct
  obtain ⟨-, ⟨f, hf, he⟩, L, hl⟩ := ct
  have st := c.run.state
  rw [hl] at st
  have st := st.2.2
  rw [if_pos c.hp, c.sent] at st
  by_cases le : h.v.len ≤ h.P.depth
  · rw [min_eq_left (by omega)] at st
    have := c.stage (le.trans h.P.depth_le_span)
    rw [seq_enter (V := m.2.1.shown h.rid (rWant m i h T) h.v.seen 0 (rAsk m i h T) (rU m i h B T) hit) (B := B) st hf c.hB
      c.run.record.2.2.1 (by rw [c.req]; exact ⟨c.hp, Nat.succ_le_succ le, by omega⟩)]
    obtain rfl : y = f (h.P.early i (Program.held i (m.2.1.F.streams h.P h.rid))) := Option.some.inj (c.hy.symm.trans he)
    refine congrArg _ (funext fun w => ?_)
    simp only [rFunc, rEnter, if_pos le]
    rw [c.extend le, c.req]
    rfl
  · rw [min_eq_right (by omega)] at st
    rw [seq_enter_void (V := m.2.1.shown h.rid (rWant m i h T) h.v.seen 0 (rAsk m i h T) (rU m i h B T) hit) (B := B) st c.hB
      (by rw [c.req]; exact fun k => Nat.not_succ_le_self _ k.2.1)]
    simp only [rFunc, rEnter, if_neg le]
    exact (PMF.bind_const _ _).symm

/-- **The round in the middle game.** -/
theorem round_law (ok : G.Ok) (hX : X.Ok M) (hs : Inv X M m Γ (some (i, n))) (hh : Γ.hist i n = some h)
    (hB : m.2.1.F.records h.rid = some B) (hT : m.1.tracks h.rid = some T) (lt : h.v.len < h.P.last) (hp : i ∈ h.P.preparers)
    {y : G.Entry} (hy : h.entry (h.sent + 1) = some y) :
    sendRight X M m i n h T = (unif G.Msg).bind fun u' => (unif G.Replies).bind fun w =>
      (lawWith (tape X) (lift (rTree m i h B)) m.2.2).map fun g =>
        (.round (newMsg m i h B T y u' w g.1.2.2), newMid m i n h B T (rHit m i h B T) y u' w g.1.2.1 g.1.2.2 g.2) := by
  have c : At X M m Γ i n h B T y := ⟨ok, hX, hs, hh, hB, hT, lt, hp, hy⟩
  unfold sendRight sends₀
  rw [if_pos ⟨lt, hp⟩, onInner_bind, sendsRound_eq]
  conv_lhs => rw [show m.2 = (m.2.1, m.2.2) from rfl]
  rw [seq_points, seq_show c.fair_show, seq_reveal c.fair_reveal, lawWith_sample_seq, PMF.bind_bind, Vault.told, c.reveal_eq,
    c.show_eq]
  refine congrArg _ (funext fun u' => ?_)
  refine (congrArg (PMF.bind · _) (c.enter (rHit m i h B T) u' _)).trans ?_
  rw [PMF.bind_bind]
  refine congrArg _ (funext fun w => ?_)
  rw [lawWith_seq, tree_law _ (rPart m i h B) _ (fun hi k hk z => c.mine_part hi hk z)
    (fun hi k hk z => c.tree (rHit m i h B T) u' w hi hk z), PMF.bind_map, PMF.bind_bind]
  refine congrArg _ (funext fun g => ?_)
  simp only [Function.comp, lawWith_pure, PMF.pure_bind, onInner_pure]
  rfl

end SeedEngine.Proof.Game
