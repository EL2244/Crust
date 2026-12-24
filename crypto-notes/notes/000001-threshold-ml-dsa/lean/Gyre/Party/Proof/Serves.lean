import Gyre.Party.Statement.Progress
/-! # The coordinator serves only parties that it has listed -/
noncomputable section
namespace Gyre.Party
open Common Classical
open Gyre.Engine (Plan)
variable {O : Oracles} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop}
  {dec : ℕ → ℕ → List (ℕ × List Fq) → Option (List (ℕ × List Fq))} {assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes}
  {S : List ℕ} {c : Lead} {a : Answers}

/-- All senders lie in `S`. -/
def From (S : List ℕ) (a : Answers) : Prop := ∀ x ∈ a, x.1 ∈ S
/-- The members, the parties that vouched and those whose answers are held lie in `S`. -/
def Within (S : List ℕ) (c : Lead) : Prop := (∀ i ∈ c.members, i ∈ S) ∧ From S c.vouched.2.1 ∧ From S c.held
theorem From.filter (h : From S a) (p) : From S (a.filter p) := fun x hx => h x (List.mem_filter.1 hx).1
theorem From.map (h : From S a) (f : ℕ × Bytes → Bytes) : From S (a.map fun x => (x.1, f x)) := fun x hx => by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact h y hy
theorem within_foldl {α : Type} {f : Lead → α → Lead} (hf : ∀ d x, Within S d → Within S (f d x)) :
    ∀ (l : List α) (c : Lead), Within S c → Within S (l.foldl f c)
  | [], _, h => h
  | x :: l, c, h => within_foldl hf l _ (hf c x h)
theorem Within.served (h : Within S c) : ∀ i ∈ c.served, i ∈ S := fun i hi => by
  unfold Lead.served at hi
  split_ifs at hi
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi; exact h.2.1 x hx
  · exact h.1 i (List.mem_filter.1 hi).1
theorem Within.outgoing (h : Within S c) : From S c.outgoing := fun x hx => by
  unfold Lead.outgoing at hx
  split_ifs at hx <;> obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  · exact h.2.1 j hj
  · exact h.served j hj
theorem Within.missed (h : Within S c) (a i) : Within S (c.missed a i) := by unfold Lead.missed; split_ifs <;> exact h
theorem Within.back (h : Within S c) (i b) : Within S (c.back i b) := by unfold Lead.back; split_ifs <;> exact h
theorem Within.enter (h : Within S c) (P) : Within S (c.enter H E P) := by
  unfold Lead.enter; split <;> (try split_ifs) <;> exact h
theorem Within.sort (h : Within S c) {r : List (ℕ × Option Bytes)} (hr : ∀ x ∈ r, x.1 ∈ S) :
    From S (c.sort O r).1 ∧ Within S (c.sort O r).2 := by
  unfold Lead.sort
  generalize hF : (fun (x : Answers × Lead) (y : ℕ × Option Bytes) => _) = F
  suffices g : ∀ (l : List (ℕ × Option Bytes)) (p : Answers × Lead), (∀ x ∈ l, x.1 ∈ S) → From S p.1 ∧ Within S p.2 →
    From S (l.foldl F p).1 ∧ Within S (l.foldl F p).2 from g r _ hr ⟨nofun, h⟩
  intro l
  induction l with
  | nil => exact fun _ _ h => h
  | cons x l ih =>
    intro p hl hp
    refine ih _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) ?_
    have hx := hl x (List.mem_cons_self ..)
    obtain ⟨i, r⟩ := x
    obtain ⟨a, d⟩ := p
    rw [← hF]
    dsimp only
    generalize hD : (if d.away.getD (d.place i) false = true then d else { d with sent := d.sent.set (d.place i) (d.log.length - 1 + 1) }) = D
    have hD' : Within S D := by rw [← hD]; split_ifs <;> exact hp.2
    have more (b : Bytes) : From S (a ++ [(i, b)]) := fun y hy => (List.mem_append.1 hy).elim (hp.1 y) fun e => List.mem_singleton.1 e ▸ hx
    split_ifs <;> first | exact ⟨hp.1, hD'⟩ | exact ⟨hp.1, hD'.back _ _⟩ | exact ⟨more _, hD'⟩
theorem Within.attested (h : Within S c) (r) : Within S (c.attested O r).2 := by
  simp only [Lead.attested]
  generalize hd : List.foldl _ c _ = d
  have : Within S d := hd ▸ within_foldl (fun d y g => by split_ifs <;> exact g) _ _ h
  split_ifs <;> exact this
theorem Within.dealt (h : Within S c) (ha : From S a) : Within S (c.dealt O H E a).2 := by
  have g : ∀ p, ∀ i ∈ (a.filter p).map (·.1), i ∈ S := fun p i hi => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi; exact ha.filter p x hx
  unfold Lead.dealt; dsimp only
  split_ifs <;> first | exact h | exact ⟨g _, h.2⟩
theorem Within.object (h : Within S c) (a) : Within S (c.object O a) := by
  unfold Lead.object; split_ifs
  · exact h
  · refine within_foldl (fun d x g => ?_) _ _ h
    obtain ⟨i, b⟩ := x
    dsimp only
    split
    · split_ifs <;> exact g
    · exact g
theorem Within.answered (h : Within S c) (a) : Within S (c.answered a).2 := by
  simp only [Lead.answered]
  generalize hd : List.foldl _ c _ = d
  have : Within S d := hd ▸ within_foldl (fun d y g => by split_ifs; exacts [g, g.missed _ _]) _ _ h
  split_ifs <;> exact this
theorem Within.announce (h : Within S c) (k) : Within S (c.announce O k).2 := by
  simp only [Lead.announce]; cases k c.sums <;> simp only [] <;> split_ifs <;> exact h
theorem Within.parts (h : Within S c) (k a) : Within S (c.parts O k a).2 := by
  simp only [Lead.parts]
  generalize hd : Lead.object O _ a = d
  have : Within S d := hd ▸ Within.object (by exact h) a
  split_ifs <;> first | exact this | exact Within.announce (by exact this) k
theorem Within.relay (h : Within S c) (ha : From S a) (kind mode) {f : Lead → Lead} (hf : ∀ d, Within S d → Within S (f d)) :
    Within S (c.relay O a kind f mode).2 := by
  simp only [Lead.relay]
  split_ifs
  · exact h
  · exact hf _ ⟨h.1, (ha.filter _).map _, h.2.2⟩
theorem Within.decoded (h : Within S c) {kind n tags g d} (e : c.decoded dec a kind n tags = some (g, d)) : Within S d := by
  simp only [Lead.decoded, Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨g', -, -, rfl⟩ := e
  exact h
theorem Within.opening (h : Within S c) (ha : From S a) {n o own d} (e : c.opening O dec a n = some (o, own, d)) : Within S d := by
  simp only [Lead.opening, Option.map_eq_some_iff] at e
  obtain ⟨⟨g, d'⟩, e', e⟩ := e
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, -, rfl⟩ := e
  exact ⟨(h.decoded e').1, (ha.filter _).map _, (h.decoded e').2.2⟩
theorem Within.shares (h : Within S c) (ha : From S a) (v k) : Within S (c.shares O H E dec v k a).2 := by
  simp only [Lead.shares]
  split
  · split_ifs <;> exact h
  · next e =>
    have g := h.opening ha e
    split <;> (try split_ifs) <;> first | exact g | exact Within.enter (by exact g) _
theorem Within.signature (h : Within S c) (n k) : Within S (c.signature O E dec assemble n k a).2 := by
  unfold Lead.signature
  cases e : c.decoded dec a 10 n 0 with
  | none => exact h
  | some y =>
    obtain ⟨g, d⟩ := y
    have := h.decoded e
    dsimp only [Option.elim]
    split <;> exact this
theorem Within.replay (h : Within S c) (a) : Within S (c.replay O H E Ends a).2 := by
  simp only [Lead.replay]
  generalize hd : List.foldl _ c _ = d
  have : Within S d := hd ▸ within_foldl (fun d y g => by split_ifs; exacts [g, g.missed _ _]) _ _ h
  split_ifs <;> exact this
theorem Within.strike (h : Within S c) : Within S c.strike.2 := by
  simp only [Lead.strike]
  generalize hd : List.foldl _ c _ = d
  have : Within S d := hd ▸ within_foldl (fun d y g => by split_ifs <;> exact g) _ _ h
  split_ifs <;> exact this
theorem Within.stored (h : Within S c) (rho t a) : Within S (c.stored O E Ends rho t a).2 := by
  simp only [Lead.stored]; split_ifs <;> exact h
theorem Within.incoming (h : Within S c) (r) : Within S (c.incoming O H E Ends dec assemble r).2 := by
  have last (d : Lead) (a : Answers) (g : Within S d) (ha : From S a) : Within S (match d.mode, d.plan with
      | .dealing, _ => d.dealt O H E a
      | .answers, _ => d.answered a
      | .votes, _ => d.relay O a 9 id .seeds
      | .seeds, _ => d.replay O H E Ends a
      | .running, .sum _ k => d.parts O k a
      | .running, .echo k => if d.locked ∧ d.task.kind = Kind.sign ∧ a.length < d.task.who.T then d.strike else
        let d := d.object O a
        if d.Objected then d.askAnswers else if ¬ d.locked ∧ ∃ x ∈ a, x.2 = [3] then d.vote
        else d.relay O a 5 (fun d => { d with view := O.view d.view 5 [] }.enter H E k) .running
      | .running, .show v _ k => d.shares O H E dec v k a
      | .running, .tell v k => if d.task.kind = Kind.reshare then d.given O a else d.signature O E dec assemble v.length k a
      | .running, .store rho t _ => d.stored O E Ends rho t a
      | _, _ => d.fail : Event × Lead).2 := by
    split
    · exact g.dealt ha
    · exact g.answered a
    · exact g.relay ha _ _ fun _ h => h
    · exact g.replay a
    · exact g.parts _ a
    · dsimp only
      split_ifs
      · exact g.strike
      · exact g.object a
      · exact g.object a
      · exact (g.object a).relay ha _ _ fun _ h => Within.enter (by exact h) _
    · exact g.shares ha _ _
    · split_ifs
      · exact g
      · exact g.signature _ _
    · exact g.stored _ _ a
    · exact g
  unfold Lead.incoming
  split_ifs
  · exact h
  · exact h
  · exact h.attested _
  · extract_lets replies
    obtain ⟨g1, g2⟩ := h.sort (O := O) (r := replies) fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx; exact h.served i hi
    split
    next a d e =>
    rw [e] at g1 g2
    split_ifs
    · exact ⟨g2.1, g2.2.1, g1⟩
    · exact last { d.name d.lacking with held := [], side := .none } _ ⟨g2.1, g2.2.1, nofun⟩ fun x hx =>
        (List.mem_merge.1 hx).elim (g2.2.2 x) (g1 x)
    · exact last d a g2 g1
theorem Within.sign (h : Within S c) (m p a) : Within S (c.sign O m p a).2 := by
  unfold Lead.sign
  split
  · dsimp only; split_ifs <;> exact h
  · exact h
theorem within_lead {x book hellos} (e : lead O x book hellos = some c) (h : ∀ i, (hellos.getD (i - 1) none).isSome → i ∈ x.who.all → i ∈ S) :
    Within S c := by
  simp only [lead, Option.bind_eq_bind] at e
  split_ifs at e
  · obtain ⟨B, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain rfl := Option.some.inj e
    refine ⟨fun i hi => ?_, nofun, nofun⟩
    obtain ⟨h1, h2⟩ := List.mem_filter.1 (List.mem_of_mem_take hi)
    obtain ⟨-, -, -, b, hb, -⟩ := @of_decide_eq_true _ (_) h2
    exact h i (by rw [Option.mem_def.1 hb]; rfl) h1
  · cases e
end Gyre.Party
