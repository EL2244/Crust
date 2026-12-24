import RobustTables.Proof.Sound.ReleaseFacts

/-! # Progress: the bodies of one request open in order -/
noncomputable section
namespace RobustTables.Sound.Release
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal bits Valid)
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {Z : X.Cheats} {u u' : Both' Z} {ε : ℝ}
variable {e : Name → Vec 5 Fq} {toss : Toss} {D : List Fp} {m : p.Party → (Terms X.R × (Fin 16 → Vec 5 Fq)) × Tags} {w : X.Walk}

variable (g m w) in
/-- The terms in the body of `j`, under the chain that the coordinator holds. -/
def inner (j l : p.Party) : X.R.K := if l ∈ w.view.list.signers then (m j).1.1.2.2.2 (.ofNat 16 w.height) l -
  (g.stream (.body w.view (.ofNat 16 w.height) j (w.chain j)) : (p.Party → X.R.K) × Vec 5 Fq).1 l else 0
variable (g m w) in
def total (l : p.Party) : X.R.K := ∑ j ∈ w.view.list.signers, inner g m w j l
variable (g m w) in
/-- The record after the bodies have opened. -/
def opened : X.Walk := { w with
  opens := fun j => w.opens j + (0, 0, 0, 0, Pi.single (.ofNat 16 w.height) (inner g m w j)), height := w.height + 1, last := w.chain }
variable (C C' key g Z toss D m w u) in
/-- The premises at a position that opens. -/
structure At : Prop where
  set : Firm.Set C key g Z u
  walk : Walking C C' key g Z toss D w u
  chained : Chained C C' g w u.2.2.1.desk
  lt : w.height < done w.view
  stepped : ∀ j ∈ w.view.list.signers \ C, Stepped C C' key g u.2.2.1.desk u.2.2.2 w.view w.chals j (m j)
  body : ∀ i, Released w.view i → bodyView w.view i = w.view
namespace At
variable (a : At C C' key g Z u toss D m w)
include a
theorem small : w.height < 16 := lt_sixteen a.walk.within a.lt
theorem val : (Fin.ofNat 16 w.height).val = w.height := val_ofNat a.small
theorem released : Released w.view (Fin.ofNat 16 w.height) := by rw [a.val]; exact ⟨a.walk.low, a.lt⟩
theorem le : done w.view ≤ w.chals.length := by have := a.walk.numbers.2.1; omega
theorem toss_eq : w.view.toss = toss := a.walk.toss_eq (steps_ne a.lt)
theorem chain {j} (hj : j ∈ w.view.list.signers \ C) : w.chain j = chainAt C' g u.2.2.1.desk w.view w.height j := by
  have := a.chained j hj; rwa [if_neg (by have := a.lt; omega)] at this
theorem chain' {j} (hj : j ∈ w.view.list.signers \ C) :
    w.chain j = (u.2.2.1.desk.setting []).chain C' w.view (g.secrets w.view.list) (.ofNat 16 w.height) j := (a.chain hj).trans (chainAt_eq _ _ a.small _)
theorem ready (ps : PaddedStep) : Ready C C' key g (opened g m w) u.2 where
  form := a.walk.form
  laid := a.walk.laid
  within := a.walk.within
  holding := a.walk.holding
  height := a.lt
  opens j hj := by
    show w.opens j + _ = below (w.height + 1) (padded C C' key g _ _ w.view w.chals j)
    rw [below_succ _ a.small, ← a.walk.opens j hj, padded_body ps _ _ a.walk.length a.released]
    congr 6
    funext l
    have := ((a.stepped j hj).body _ a.released).1
    rw [inner, a.chain' hj]
    split
    · rw [this l ‹_›, add_sub_cancel_right]
    · exact (if_neg fun h => ‹¬ _› h.2).symm
  last := .inr fun j hj => by
    show w.chain j = (u.2.2.1.desk.setting []).chain C' (bodyView w.view w.height) (g.secrets w.view.list) (.ofNat 16 w.height) j
    rw [a.body _ ⟨a.walk.low, a.lt⟩, a.chain' hj]
/-- A tag of an honest signer that is met. -/
theorem seed (fine : X.Fine C C' ε) {c : Bool} {j} (hj : j ∈ w.view.list.signers \ C)
    (good : Good C C' key g Z (.inl (.inr (.late (.tag w.view (.ofNat 16 w.height) j (.seed c (total g m w j)))))) u
      (g.tag w.view (.ofNat 16 w.height) j (.seed c (total g m w j))))
    (h : g.tag w.view (.ofNat 16 w.height) j (.seed c (total g m w j)) = (m j).2.2 (.ofNat 16 w.height) c) :
    total g m w j = seedOf C' g u.2.2.1.desk w.view (.ofNat 16 w.height) j c ∧ (j ∉ C' → ∃ x y r, Picked g.hash key u.2.2.2 w.view.list w.height x y r ∧
      u.2.2.2.shifts (w.view.toss, w.view.list, w.height) = some y ∧ w.chals.getD w.height 0 = chalAt g.hash key w.view.list x y r ∧
      (u.2.2.2.Passes key x (chalAt g.hash key w.view.list x y r) ↔ c = true) ∧ (PassesAt u.2.2.2 w.view w.height ↔ c = true)) := by
  obtain ⟨h1, h2⟩ := met_seed a.set fine a.walk.laid a.walk.within a.walk.holding a.released a.le hj good
    (h.trans (((a.stepped j hj).body _ a.released).2.2 c))
  refine ⟨h1, fun out => ?_⟩
  obtain ⟨t, tr, ps⟩ := h2 out
  rw [a.val] at ps
  obtain ⟨x, y, r, k1, k2, k3, k4⟩ := picked_of (g := g) (a.toss_eq ▸ a.walk.picks _ (a.lt.trans_le a.le)) t (tr _ a.lt)
  exact ⟨x, y, r, k1, k2, k3, k4.trans ps, ps⟩
/-- After a dispute that holds, each sum is the seed for the true bit. -/
theorem total_eq (fine : X.Fine C C' ε) (ts : TermSums) (h : below (w.height + 1) (∑ j ∈ w.view.list.signers,
      (terms C' u.2.2.1.desk (values key u.2.2.2) (g.secrets w.view.list) w.view w.chals j - below (w.height + 1) ((opened g m w).opens j))) = 0)
    {l} (hl : l ∈ w.view.list.signers) :
    total g m w l = seedOf C' g u.2.2.1.desk w.view (.ofNat 16 w.height) l (decide (PassesAt u.2.2.2 w.view w.height)) := by
  have t := (ts p X ε C' key u.2.2.1.desk u.2.2.2 g w.view w.chals fine.ok fine.card a.walk.form.card a.walk.within).2.2.2.2 _ a.released l hl
  rw [a.val] at t
  have z := congrArg (fun x : X.Opens => x.2.2.2.2 (.ofNat 16 w.height) l) h
  simp only [opened, below_add_single a.small (a.walk.shut _)] at z
  simp only [below, a.val, Nat.lt_succ_self, if_true, sum_sub_distrib, Prod.snd_sub, Pi.sub_apply, Prod.snd_zero, Pi.zero_apply, sub_eq_zero] at z
  rw [← t, z]
  simp only [Prod.snd_sum, Finset.sum_apply, Prod.snd_add, Pi.add_apply, Pi.single_eq_same, body_zero (a.walk.shut _) a.val.ge, Pi.zero_apply, zero_add, total]
/-- After a refusal by all the next position may open. -/
theorem next (ps : PaddedStep) (r : Refused g.hash key u.2.2.2 w.view.list w.height)
    (h : ∀ j ∈ w.view.list.signers \ C, total g m w j = seedOf C' g u.2.2.1.desk w.view (.ofNat 16 w.height) j false) :
    let w' : X.Walk := { opened g m w with chain := fun j => ((w.chain j).1, (w.chain j).2.1, (w.chain j).2.2 ++ [total g m w j]) }
    Walking C C' key g Z toss D w' u ∧ Chained C C' g w' u.2.2.1.desk := by
  have y := a.ready ps
  refine ⟨⟨⟨y.form, y.laid, y.within, y.holding, y.height, y.opens, y.last⟩, a.walk.fixed, a.walk.opened, a.walk.toss_eq, a.walk.length, a.walk.picks,
    a.walk.low.trans (Nat.le_succ _), fun k hk => ?_, fun j => below_add_single a.small (a.walk.shut j) _, ?_, ⟨a.walk.numbers.1, a.walk.numbers.2.1, fun i => ?_⟩,
    fun d j => ?_, fun i hi j => ?_⟩, fun j hj => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with lt | rfl
    exacts [a.walk.refused k lt, r]
  · simpa only [opened, Prod.fst_add, add_zero] using a.walk.coin
  · simpa only [opened, Prod.fst_add, Prod.snd_add, add_zero] using a.walk.numbers.2.2 i
  · simpa only [opened, Prod.fst_add, Prod.snd_add, add_zero] using a.walk.gates d j
  · simpa only [opened, Prod.fst_add, Prod.snd_add, add_zero] using a.walk.guards i hi j
  · have := a.lt
    refine (if_neg (by show ¬ done w.view = 0; omega)).mpr ?_
    show (_, _, _) = chainAt C' g _ w.view (w.height + 1) j
    rw [chainAt_succ, ← a.chain hj, h j hj]
end At
end Release
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Release

/-- The bodies of one request open in order, up to the end of the list. -/
theorem releases_of (keeps : Keeps) (net : KeepsNet) (dec : Decodes) (ts : TermSums) (ps : PaddedStep) (cl : Closes) (ds : Disputes) (rs : Rescues) : Releases := by
  intro p X C C' Q ε key g Z fine e toss D m n
  induction n with
  | zero =>
    intro w u r u' set walk ch hn st bv h
    obtain ⟨rfl, rfl⟩ : r = .ok (.inl w) ∧ u' = u := h
    exact ⟨.refl _ _, rfl, rfl, hn, walk, ch⟩
  | succ n ih =>
    intro w u r u' set walk ch hn st bv h
    have a : At C C' key g Z u toss D m w := ⟨set, walk, ch, by omega, st, bv⟩
    have hk : u.2.2.1.desk.book.key ≠ none := by rw [set.key]; nofun
    obtain ⟨j₀, hj₀⟩ : (w.view.list.signers \ C').Nonempty := card_pos.1 ((Nat.zero_le _).trans_lt (fine.outside walk.form.card.ge).1)
    have out₀ := (mem_sdiff.1 hj₀).2
    have hon₀ : j₀ ∈ w.view.list.signers \ C := mem_sdiff.2 ⟨(mem_sdiff.1 hj₀).1, fun c => out₀ (fine.sub c)⟩
    rw [List.range'_succ, release'] at h
    replace h := bind_does.1 h; obtain ⟨b, u₁, h₁, h⟩ := h
    obtain ⟨rfl, rfl⟩ := runs_streams (y := fun j => g.stream (.body w.view (.ofNat 16 w.height) j (w.chain j)))
      (fun j a t h => runs_hash (z := .body w.view (.ofNat 16 w.height) j (w.chain j)) h) h₁
    dsimp only at h
    replace h := bind_does.1 h; obtain ⟨no, u₂, h₂, h⟩ := h
    obtain ⟨rfl, hno, gno⟩ := runs_met h₂
    replace h := bind_does.1 h; obtain ⟨yes, u₃, h₃, h⟩ := h
    obtain ⟨rfl, hyes, gyes⟩ := runs_met h₃
    replace hno : no = {j ∈ w.view.list.signers |
      g.tag w.view (.ofNat 16 w.height) j (.seed false (total g m w j)) = (m j).2.2 (.ofNat 16 w.height) false} := hno
    replace hyes : yes = {j ∈ w.view.list.signers |
      g.tag w.view (.ofNat 16 w.height) j (.seed true (total g m w j)) = (m j).2.2 (.ofNat 16 w.height) true} := hyes
    have inNo {j} (hj : j ∈ w.view.list.signers \ C) (h : j ∈ no) := a.seed fine hj (gno j) (by rw [hno] at h; exact (mem_filter.1 h).2)
    have inYes {j} (hj : j ∈ w.view.list.signers \ C) (h : j ∈ yes) := a.seed fine hj (gyes j) (by rw [hyes] at h; exact (mem_filter.1 h).2)
    replace h := path_run_ite.1 h; rcases h with ⟨c, h⟩ | ⟨cn, h⟩
    · obtain ⟨x, y, k, pk, -, -, pass, -⟩ := (inNo hon₀ (c ▸ (mem_sdiff.1 hon₀).1)).2 out₀
      obtain ⟨w1, w2⟩ := a.next ps ⟨x, y, k, pk, by simpa using pass⟩ fun j hj => (inNo hj (c ▸ (mem_sdiff.1 hj).1)).1
      have hn' : w.height + 1 + n = done w.view := by omega
      have step := fun k₁ k₂ k₃ k₄ => ih _ u₃ r u' k₁ w1 w2 k₂ k₃ k₄
      exact step set hn' st bv h
    replace h := path_run_ite.1 h; rcases h with ⟨c, h⟩ | ⟨cy, h⟩
    · obtain ⟨x, y, k, pk, sh, hc, pass, -⟩ := (inYes hon₀ (c ▸ (mem_sdiff.1 hon₀).1)).2 out₀
      have acc j (hj : j ∈ w.view.list.signers \ C) := (inYes hj (c ▸ (mem_sdiff.1 hj).1)).1
      have first : First g.hash key u₃.2.2.2 w.view.list e w.height (sigAt g.hash key u₃.2.2.2 w.view.list x y k (e x.attempt, 0)) :=
        ⟨walk.refused, x, y, k, pk, pass.2 rfl, rfl⟩
      replace h := bind_does.1 h; obtain ⟨lock, u₄, h₄, h⟩ := h
      obtain ⟨rfl, rfl⟩ := runs_streams (y := fun j => g.stream (.lock w.view (.ofNat 16 w.height) j (total g m w j)))
        (fun j a t h => runs_hash (z := .lock w.view (.ofNat 16 w.height) j (total g m w j)) h) h₄
      replace h := bind_does.1 h; obtain ⟨σ, u₅, h₅, h⟩ := h
      obtain ⟨q₅, hσ⟩ := runs_assembled hk pk.1 sh pk.2.2 h₅
      have s₅ := (set.runs keeps net fine h₅).1
      have b₅ := q₅.beside w.view.list
      replace h := bind_does.1 h; obtain ⟨t, u₆, h₆, h⟩ := h
      obtain ⟨rfl, ht⟩ := runs_accepted h₆
      replace h := path_run_ite.1 h; rcases h with ⟨ct, h⟩ | ⟨ct, h⟩
      · replace h := bind_works.1 h; rcases h with ⟨x, h₇, -⟩ | ⟨_, u₇, h₇, h⟩
        · obtain ⟨_, -, e⟩ := runs_orders.1 h₇; cases e
        replace h := path_run_pure.1 h; obtain ⟨rfl, rfl⟩ := h
        obtain ⟨_, h₇, -⟩ := runs_orders.1 h₇
        obtain ⟨b₇, fr⟩ := (cl p X C C' Q ε key g Z fine).1 w.view w.chals (.ofNat 16 w.height) (total g m w) u₆ u' s₅ walk.form (q₅.held ▸ walk.opened)
          a.released.2 a.le (q₅.held ▸ acc) (by rw [a.val]; exact h₇)
        rw [a.val] at fr
        exact ⟨b₅.trans b₇, ⟨ht.1 ct, _, first.kept ((b₅.trans b₇).kept _)⟩, fr⟩
      · replace h := path_run_lift_bind.1 h; obtain ⟨o, u₇, h₇, h⟩ := h
        have pos := position_eq pk.1
        obtain ⟨b₇, ho⟩ := rs p X C C' Q ε key g Z fine w.view w.chals (.ofNat 16 w.height) (total g m w)
          (fun j => (m j).1.2 (.ofNat 16 w.height) - (g.stream (.body w.view (.ofNat 16 w.height) j (w.chain j)) : (p.Party → X.R.K) × Vec 5 Fq).2 -
            (g.stream (.lock w.view (.ofNat 16 w.height) j (total g m w j)) : Vec 5 Fq)) u₆ o u₇ s₅ walk.form (q₅.held ▸ walk.laid) walk.within
          (q₅.fixed ▸ walk.fixed) (q₅.held ▸ walk.holding) (q₅.held ▸ walk.opened) a.released (bv _ a.released) a.le (fun j hj => ⟨q₅.held ▸ acc j hj, by
            rw [q₅.held, b₅.values, ((st j hj).body _ a.released).2.1, ← a.chain' hj, ← acc j hj]; abel⟩) (by rw [a.val]; exact h₇)
        have nonces : u₆.2.2.2.nonces = u₄.2.2.2.nonces := by obtain ⟨T, e, -⟩ := q₅.vault; rw [e]
        have b := b₅.trans b₇
        rcases o with _ | ⟨x', z⟩
        · replace h := path_run_pure.1 h; obtain ⟨rfl, rfl⟩ := h
          refine ⟨b, ⟨_, first.kept (b.kept _), fun v => ct (ht.2 ?_)⟩, a.val ▸ ho.1⟩
          rw [hσ, decode_congr ho.2]
          have d := (dec p X ε C' (u₆.2.2.1.desk.at' none) (u₆.2.2.1.desk.at' (some (.attempt x.attempt))) (modq key.2.1) (u₄.2.2.2.nonces x.attempt).mask
            (chalAt g.hash key w.view.list x y k) fine.ok fine.card).1 _ walk.form.card
          rw [← modq_scale] at d
          have same : (u₆.2.2.1.desk.setting w.chals).response C' w.view (values key u₆.2.2.2) (Fin.ofNat 16 w.height) =
              response C' (u₆.2.2.1.desk.at' none) (u₆.2.2.1.desk.at' (some (.attempt x.attempt))) (modq key.2.1) (u₄.2.2.2.nonces x.attempt).mask
                (chalAt g.hash key w.view.list x y k) := by
            funext j
            simp only [Setting.response, Setting.attempt, Desk.setting, values, a.val, pos, hc, nonces]
          rw [same, d]
          exact v
        · replace h := bind_does.1 h; obtain ⟨σ', u₈, h₈, h⟩ := h
          replace h := path_run_pure.1 h; obtain ⟨rfl, rfl⟩ := h
          obtain ⟨q₈, hσ'⟩ := runs_assembled (by rw [b.key]; exact hk) pk.1 ((b.kept w.view.list).2.2 _ _ sh) pk.2.2 h₈
          have b' := b.trans (q₈.beside _)
          refine ⟨b', ⟨ho.1.1, ho.1.2, ?_⟩, trivial⟩
          rintro _ ⟨⟩
          have : σ' = sigAt g.hash key u₄.2.2.2 w.view.list x y k (e x.attempt, 0) := by rw [hσ', ho.2, a.val, pos, hc, nonces]; rfl
          exact this ▸ first.kept (b'.kept _)
    · replace h := bind_works.1 h; rcases h with ⟨x, h₄, rfl⟩ | ⟨_, u₄, h₄, h⟩
      · exact ds p X C C' Q ε key g Z fine (opened g m w) _ _ _ set (a.ready ps) h₄
      obtain ⟨b₄, zero⟩ := ds p X C C' Q ε key g Z fine (opened g m w) _ _ _ set (a.ready ps) h₄
      have tag (c : Bool) (hc : decide (PassesAt u₃.2.2.2 w.view w.height) = c) {j} (hj : j ∈ w.view.list.signers \ C) :
          g.tag w.view (.ofNat 16 w.height) j (.seed c (total g m w j)) = (m j).2.2 (.ofNat 16 w.height) c := by
        rw [((st j hj).body _ a.released).2.2 c, a.total_eq fine ts zero (mem_sdiff.1 hj).1, hc]
      have ev := named_on (P := PassesAt u₃.2.2.2 w.view w.height) fine walk.form.card (hyes ▸ filter_subset _ _ : yes ⊆ _) (hno ▸ filter_subset _ _ : no ⊆ _) cy cn
        (fun P j hj => hyes ▸ mem_filter.2 ⟨(mem_sdiff.1 hj).1, tag true (decide_eq_true P) hj⟩)
        (fun P j hj => hno ▸ mem_filter.2 ⟨(mem_sdiff.1 hj).1, tag false (decide_eq_false P) hj⟩) fun j hj out => by
          obtain ⟨_, _, _, -, -, -, -, P⟩ := (inYes (mem_sdiff.2 ⟨(hyes ▸ filter_subset _ _ : yes ⊆ _) hj, fun c => out (fine.sub c)⟩) hj).2 out
          exact P.2 rfl
      replace h := bind_works.1 h; rcases h with ⟨x, h₅, rfl⟩ | ⟨_, u₅, h₅, h⟩
      · obtain ⟨rfl, ⟨e, -⟩ | ⟨e, -⟩⟩ := runs_raise h₅
        · cases e; exact ⟨b₄, ev⟩
        · cases e
      · obtain ⟨-, ⟨e, -⟩ | ⟨-, e⟩⟩ := runs_raise h₅
        · cases e
        · exact (ev.1.ne_empty e).elim

end RobustTables.Sound
