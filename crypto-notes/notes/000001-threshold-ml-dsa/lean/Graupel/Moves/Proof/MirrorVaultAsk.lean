import Graupel.Moves.Proof.MirrorVaultClean
/-! # Across resharing: a call of the PRF gets one value on both sides -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Falls.Mirror (go_bind go_map go_pure go_call)
open Graupel.Reshare.Moves.Wide (Memory)
variable {E : Evaluator} {L : Line} {kem : Kem} {G : World E L kem} {v v' : Vault L kem} {h : Label L kem.CT} {k : Key} {x : PrfIn kem.CT}

/-- The value under the hidden key h at x lies in a table below front. -/
def Inside (v : Vault L kem) (h : Label L kem.CT) (x : PrfIn kem.CT) : Prop :=
  (∃ c y o, x = .base y ∧ ((∃ i, h = .coin (c, i) o) ∨ ∃ i j, h = .pair c o i j) ∧ v.Inner o) ∨
  (∃ rid lo hi p, x = .point rid lo hi p ∧ v.Inner (some rid)) ∨
  ∃ s o fresh view, h = .coin s o ∧ x = .draw (oldNo s.2) fresh .blinds view ∧ v.Inner o
/-- Any other value lies in the stores' own tables. -/
theorem secret_own (t : v.Twin v') (n : ¬ Inside v h x) (s) : go G.reply (relayed.secret v' h k x) s = (G.D.secret v h k x, s) := by
  unfold Data.secret
  rcases h with _ | ⟨⟨c, i⟩, o⟩ | ⟨c, o, i, j⟩ | _ | _ <;> rcases x with y | _ | _ | ⟨rid, lo, hi, p⟩ | ⟨me, fresh, _ | _ | _, view⟩ | _ | _ | _
  all_goals first | rfl | simp only [relayed, tabled, means, secret, t.inside]
  all_goals rw [if_neg fun u => n ?_, if_neg fun u => n ?_]
  all_goals first
    | rfl
    | exact .inr (.inl ⟨_, _, _, _, rfl, u⟩)
    | exact .inl ⟨_, _, _, rfl, .inl ⟨_, rfl⟩, u⟩
    | exact .inl ⟨_, _, _, rfl, .inr ⟨_, _, rfl⟩, u⟩
    | exact .inr (.inr ⟨_, _, _, _, rfl, congrArg (PrfIn.draw · _ _ _) u.2, u.1⟩)
/-- The value of signing in the tables of committee c. -/
def Data.base (D : Data L kem) (c : L.Place) : (y : PrfInput) → y.Ans
  | .pad i j k x => Wide.part k (D.tab (.pad c ((k, x), i, j)))
  | .gate i j d t => D.ground (.inl (.inl ((i, j), d, t)))
  | .coins i s u x => D.rd ⟨c, i, s, u, x⟩
theorem secret_base {c y o} (e : (∃ i, h = .coin (c, i) o) ∨ ∃ i j, h = .pair c o i j) (u : v.Inner o) :
    G.D.secret v h k (.base y) = G.D.base c y ∧ (relayed (E := E)).secret v h k (.base y) = below (.inl (.read c y)) := by
  unfold Data.secret
  rcases e with ⟨i, rfl⟩ | ⟨i, j, rfl⟩ <;> simp only [relayed, tabled, means, secret, if_pos u] <;> cases y <;> exact ⟨rfl, trivial⟩
theorem secret_point {rid lo hi p} (u : v.Inner (some rid)) :
    G.D.secret v h k (.point rid lo hi p) = G.D.tab (.deal (.inl (rid, lo.party, hi.party))) ∧
      (relayed (E := E)).secret v h k (.point rid lo hi p) = (·.getD 0) <$> below (.inr (.point rid lo.party hi.party)) := by
  unfold Data.secret
  rcases h with _ | ⟨⟨c, i⟩, o⟩ | _ | _ | _ <;> simp only [relayed, tabled, means, secret, if_pos u] <;> exact ⟨rfl, trivial⟩
theorem secret_blinds {s o fresh view} (u : v.Inner o) :
    G.D.secret v (.coin s o) k (.draw (oldNo s.2) fresh .blinds view) = G.D.tab (.deal (.inr (s, view, fresh))) ∧
      (relayed (E := E)).secret v (.coin s o) k (.draw (oldNo s.2) fresh .blinds view) = (·.getD 0) <$> below (.inr (.blinds s view fresh)) := by
  unfold Data.secret
  simp only [relayed, tabled, means, secret, u, and_self, if_true]; exact ⟨rfl, trivial⟩
variable {Cov : L.Place → Prop} {led : List (Mark L kem.CT)} {l : List (Hashed E L)} {A wait} {m : Memory E L} {b : Base L}
theorem go_below (y s) : go G.reply (below y) s = G.reply (.inl y) s := rfl
theorem World.Placed.below {c i j y} (p : G.Placed l b c i j y) : G.D.below b c y = G.D.base c y := by
  cases y
  · obtain ⟨rfl, rfl, e⟩ := p; simp only [Data.below, Data.edge, e]; rfl
  · obtain ⟨rfl, rfl, e, -⟩ := p; simp only [Data.below, Data.value, e]; rfl
  · rfl
/-- The value under a key that is shown. -/
theorem secret_shown (keeps : Keeps) (reads : Reads) (apart : G.Apart l) (t : v.Twin v') (c : v'.Claims h k x) (n : ¬ v'.Hidden h)
    (tie : G.Tie Cov led l wait v' m b) (low : G.Low l A v'.claimed m b) (tidy : World.Tidy m) (calm : m.falling = none) :
    ∃ γ, go G.reply (relayed.secret v' h k x) (m, b) = (G.D.secret v h k x, m, { b with gate := γ }) ∧
      G.Low l A v'.claimed m { b with gate := γ } := by
  by_cases i : Inside v h x
  swap; · exact ⟨b.gate, secret_own t i _, low⟩
  obtain ⟨x', tag, u⟩ := c
  have fell : h.ends.1 ∈ v'.fallen ∨ h.ends.2 ∈ v'.fallen := by unfold Vault.Hidden at n; tauto
  rcases i with ⟨c, y, o, rfl, e, inn⟩ | ⟨rid, lo, hi, p, rfl, inn⟩ | ⟨s, o, fresh, view, rfl, rfl, inn⟩
  · have inn' : v'.Inner o := t.inside ▸ inn
    rw [(secret_base (G := G) e inn).1, (secret_base (G := G) e inn').2]
    suffices q : G.Pre l A v'.claimed m b (.read c y) ∧ G.D.below b c y = G.D.base c y by
      obtain ⟨γ, r⟩ := (reads E L kem G l A _ m b c y apart low).1 q.1
      have := keeps E L kem G l A _ m b _ apart low q.1
      rw [r] at this
      exact ⟨γ, (r.trans (by rw [q.2]) : G.ask m b (.read c y) = _), this⟩
    rcases e with ⟨i, rfl⟩ | ⟨i, j, rfl⟩
    · obtain ⟨cov, form⟩ := (tie.coin _ _ _ _ (fun w => by cases tag_twofold w tag.symm; exact w) u).resolve_left inn'.not_outer
      have mk := tie.full _ (fell.elim id id) cov
      cases y with
      | pad => obtain ⟨_, _, _, q⟩ := form _ (tag_pad tag); cases q
      | gate => obtain ⟨_, _, _, q⟩ := form _ (tag_gate tag); cases q
      | coins =>
        obtain ⟨_, _, rfl⟩ := tag_coins tag
        obtain ⟨_, _, _, q⟩ := form _ rfl
        cases q; exact ⟨⟨calm, mk⟩, rfl⟩
    · have mk (cov : Cov c) : i ∈ (m.book c).marked ∨ j ∈ (m.book c).marked := fell.imp (tie.full _ · cov) (tie.full _ · cov)
      cases y with
      | pad =>
        obtain rfl := tag_pad tag
        obtain ⟨cov, p⟩ := (tie.pair _ _ _ _ _ _ u).resolve_left inn'.not_outer
        exact ⟨⟨calm, p.1 ▸ p.2.1 ▸ mk cov⟩, p.below⟩
      | gate =>
        obtain rfl := tag_gate tag
        obtain ⟨cov, p⟩ := (tie.pair _ _ _ _ _ _ u).resolve_left inn'.not_outer
        obtain ⟨W, a1, a2, a3⟩ := p.2.2.2
        exact ⟨⟨calm, tidy, ⟨_, _, u⟩, W, a1, a2, a3 ▸ p.1 ▸ p.2.1 ▸ mk cov⟩, p.below⟩
      | coins =>
        obtain ⟨_, _, rfl⟩ := tag_coins tag
        exact ((tie.pair _ _ _ _ _ _ u).resolve_left inn'.not_outer).2.elim
  · have inn' : v'.Inner (some rid) := t.inside ▸ inn
    obtain rfl := tag_twofold (x := .point rid lo hi p) trivial tag
    obtain ⟨y, e, shut, ends, c1, c2⟩ := ((tie.point _ _ _ _ _ _ u).resolve_left fun q => nomatch (inn' rid rfl).symm.trans q).resolve_left
      fun q => n q.2
    rw [ends] at fell
    have ok : ∃ y ∈ b.r.runs rid, (lo.party, hi.party) ∈ y.shut ∧ (lo.party ∈ b.r.fallen y.q.old ∨ hi.party ∈ b.r.fallen y.q.new) :=
      ⟨y, e, shut, by rw [low.fallen, low.fallen]; exact fell.imp (tie.full _ · c1) (tie.full _ · c2)⟩
    rw [(secret_point (G := G) inn).1, (secret_point (G := G) inn').2, go_map, go_below]
    refine ⟨b.gate, ?_, low⟩
    simp only [World.reply, World.deal, Deal.serve, if_pos ok, eval_map, Deal.Stock.stream, Option.elim_none, tie.stock.1]
    exact Prod.ext (add_zero _) rfl
  · have inn' : v'.Inner o := t.inside ▸ inn
    have ok : s.2 ∈ b.r.fallen s.1 := by
      rw [low.fallen]; exact tie.full _ (fell.elim id id) ((tie.coin _ _ _ _ (fun w => by cases tag_twofold w tag.symm; exact w) u).resolve_left inn'.not_outer).1
    rw [(secret_blinds (G := G) inn).1, (secret_blinds (G := G) inn').2, go_map, go_below]
    refine ⟨b.gate, ?_, low⟩
    simp only [World.reply, World.deal, Deal.serve, if_pos ok, eval_map, tie.stock.2, Option.elim_none]
    rfl
theorem asks (keeps : Keeps) (reads : Reads) (_ : Stays) : Asks := fun _ _ _ G _ _ _ _ _ v v' m b k x apart clean logs same tie low tidy calm => by
  have e := clean.same logs same k x
  unfold Vault.ask Data.known
  rw [go_map, ← e]
  cases q : v'.shown k x with
  | none => exact ⟨b.gate, rfl, low⟩
  | some h =>
    obtain ⟨γ, r, w⟩ := secret_shown keeps reads apart same.toTwin (Vault.shown_some q).1 (Vault.shown_some q).2 tie low tidy calm
    exact ⟨γ, by rw [Option.elim_some, r]; rfl, w⟩
end Graupel.Reshare.Moves.Mirror
