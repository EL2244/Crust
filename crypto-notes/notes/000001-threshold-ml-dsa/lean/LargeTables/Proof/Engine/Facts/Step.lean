import LargeTables.Proof.Engine.Plan
import LargeTables.Proof.Engine.Facts.Path

/-! One step of Reach, case by case. -/
noncomputable section
namespace LargeTables.Engine
open Finset Function Classical Common SeedEngine Setting Peeks
variable {G : Setting} (C C' : Finset G.H) (X : G.Profile)

/-- The answer a agrees with the table. -/
def Pub.Agrees (s : Pub G) (z : G.Hash) (a : Hash.Ans G z) : Prop := ∀ b, s.tab z = some b → a = b
/-- The state after a call of the hash. -/
def Pub.hashed (s : Pub G) (z : G.Hash) (a : Hash.Ans G z) : Pub G :=
  { s with tab := update s.tab z (some a), clash := s.clash ∨ Clash X s.tab z a }
/-- The run after a call of the chain. -/
def chained (L : G.Live) (e : G.Pub) (a : G.Dg × G.Coins) : G.Live := { L with taken := L.taken + 1, seen := L.seen ++ [(e, a.2)], now := a.1 }
/-- The run after it has taken slices. -/
def sliced (L : G.Live) (y : G.Pts) (n : G.Mac) : G.Live :=
  { L with taken := L.taken + 1, note := n, slices := fun ρ x => if L.prog.slice x = L.taken + 1 then y ρ x else L.slices ρ x }
/-- The coin of the new level meets a node. -/
def Meeting (L L' : G.Live) : Prop :=
  ∃ ρ ∈ L.prog.rings, L.seen.length ≤ (L.prog.blocks ρ).length ∧ Meets (G.kind ρ).node (L'.seen.coins L.seen.length ρ).2
/-- The outcomes of takeAs. -/
inductive Took (L : G.Live) (s : Pub G) : G.Reply → Option G.Live → Pub G → Prop
  | slices sum y n : (L.taken + 1 ≠ L.prog.depth → n = 0) → Took L s (.slices sum y) (some (sliced L y n)) s
  | notes n a : s.Agrees (.chain L.seen.length L.now (.notes n)) a →
      Took L s (.notes n) (some (chained L (.notes n) a)) (s.hashed X (.chain L.seen.length L.now (.notes n)) a)
  | meets e a : s.Agrees (.chain L.seen.length L.now (.level e)) a → Meeting L (chained L (.level e) a) →
      Took L s (.level e) none (s.hashed X (.chain L.seen.length L.now (.level e)) a)
  | level e a : s.Agrees (.chain L.seen.length L.now (.level e)) a → ¬ Meeting L (chained L (.level e) a) →
      Took L s (.level e) (some (chained L (.level e) a)) (s.hashed X (.chain L.seen.length L.now (.level e)) a)
  | echo sum c : s.Agrees (.form L.now) c →
      Took L s (.echo sum) (some { L with taken := L.taken + 1, formCoins := c }) (s.hashed X (.form L.now) c)
  | form sum y o a : s.Agrees (.chain L.seen.length L.now (.opened (L.computed G.f' y) o)) a →
      Took L s (.form sum y o) (some (chained L (.opened (L.computed G.f' y) o) a)) (s.hashed X (.chain L.seen.length L.now (.opened (L.computed G.f' y) o)) a)
  | blind e a : s.Agrees (.chain L.seen.length L.now (.blind e)) a →
      Took L s (.blind e) (some (chained L (.blind e) a)) (s.hashed X (.chain L.seen.length L.now (.blind e)) a)
  | last sum y : Took L s (.last sum y) (some { L with taken := L.taken + 1 }) s

namespace Pub
variable (s : Pub G)
def drew (i : G.H) (a : G.Dg) : Pub G :=
  { s with salts := s.salts.draw i a, drawn := insert a s.drawn, clash := s.clash ∨ a ∈ s.drawn ∨ ∃ z, s.tab z ≠ none ∧ a ∈ holds X z }
def say (i : G.H) (n : ℕ) (m : G.Sent) : Pub G := { s with said := put s.said i n (s.said i n ++ [m]) }
/-- The new run at a start. -/
def born (i : G.H) (y : G.Request) (rid : G.Dg) (priv : G.Priv) : Past G :=
  ⟨{ prog := y.prog, rid, priv, given := fun ρ x => (y.prog.given i s.store (s.memory i) ρ x).getD 0 },
    fun ρ x => (G.kind ρ).fill (y.prog.shape ρ x).used C' 0 (s.given y.prog ρ x) i, []⟩
/-- The state at a start, before the message. -/
def begun (i : G.H) (p : Past G) : Pub G := { s.set i (s.salts.count i) p .live with
  salts := s.salts.spend i, run := update s.run p.L.rid (update (s.run p.L.rid) i (some (s.salts.count i))), said := put s.said i (s.salts.count i) [] }
def tested (i : G.H) (p : Past G) (e : G.Reply) : Pub G := { s with forged := s.forged ∨ s.Forges C i p e }
/-- The state after a reply, before the message. -/
def went (i : G.H) (n : ℕ) (p : Past G) : Pub G :=
  { s.set i n p .live with early := s.early ∨ (p.L.taken = p.L.prog.depth ∧ (s.set i n p .live).Early C p.L.rid) }
def opened (p : Past G) (m : Option (G.H → G.Outs)) : Pub G :=
  { s with first := update s.first p.L.rid (some p.L.now), made := update s.made p.L.now ((s.made p.L.now).or m) }
def kept (i : G.H) (n : ℕ) (p : Past G) (r : G.Outs) : Pub G :=
  { s with results := put s.results i n (some (p.L.now, r)), memory := update s.memory i (update (s.memory i) p.L.now r) }
end Pub
/-- The run after a reply. -/
def Past.next (p : Past G) (L : G.Live) : Past G := { p with L, trail := if p.L.seen.length < L.seen.length then p.trail ++ [L.now] else p.trail }

/-- One call: the state and log before, the answer, and the state and log after. -/
inductive Step (s : Pub G) (τ : Log G) : (c : G.Call) → Call.Ans G c → Pub G → Log G → Prop
  | hash z a : s.Agrees z a → Step s τ (.hash z) a (s.hashed X z a) τ
  | fix k : Step s τ (.fix k) () { s with known := some (s.known.getD k) } τ
  | store ρ l y : Step s τ (.store ρ l y) () { s with store := s.store.put ρ l y } τ
  | draw i a : i ∉ C → s.known.isSome → Step s τ (.draw i) (some a) (s.drew X i a) τ
  | drawNo i : ¬ (i ∉ C ∧ s.known.isSome) → Step s τ (.draw i) none s τ
  | startNo i x priv : (∀ y, X x = some y → ¬ (s.salts.newest i = some (y.salt i) ∧ ∀ ρ w, (y.prog.given i s.store (s.memory i) ρ w).isSome)) →
      Step s τ (.start i x priv) none s τ
  | start i x priv y rid m p s₁ : X x = some y → s.salts.newest i = some (y.salt i) → (∀ ρ w, (y.prog.given i s.store (s.memory i) ρ w).isSome) →
      s.Agrees (.name x) rid → p = s.born C' i y rid priv → s₁ = (s.hashed X (.name x) rid).begun i p →
      Step s τ (.start i x priv) (some (rid, m)) (s₁.say i (s.salts.count i) m) (τ ++ [⟨.send i p (s₁.snap p), m⟩])
  | idle i n e : (∀ p, s.runs i n ≠ some (p, .live)) → Step s τ (.reply i n e) .stop s τ
  | undue i n e p : s.runs i n = some (p, .live) → ¬ Due p.L i e → Step s τ (.reply i n e) .stop (s.set i n p .stopped) τ
  | failed i n e p (b : Prop) : s.runs i n = some (p, .live) → Due p.L i e → ¬ b →
      Step s τ (.reply i n e) .stop (s.set i n p .stopped) (τ ++ [⟨.test i p (s.snap p) e, b⟩])
  | stopped i n e p (b : Prop) s₁ : s.runs i n = some (p, .live) → Due p.L i e → b → Took X p.L (s.tested C i p e) e none s₁ →
      Step s τ (.reply i n e) .stop (s₁.set i n p .stopped) (τ ++ [⟨.test i p (s.snap p) e, b⟩])
  | sent i n e p (b : Prop) L s₁ m s₂ : s.runs i n = some (p, .live) → Due p.L i e → b → Took X p.L (s.tested C i p e) e (some L) s₁ →
      L.taken ≠ L.levels + 4 → s₂ = s₁.went C i n (p.next L) →
      Step s τ (.reply i n e) m (s₂.say i n m) (τ ++ [⟨.test i p (s.snap p) e, b⟩] ++ [⟨.send i (p.next L) (s₂.snap (p.next L)), m⟩])
  | first i n e p (b : Prop) L s₁ s₂ m r : s.runs i n = some (p, .live) → Due p.L i e → b → Took X p.L (s.tested C i p e) e (some L) s₁ →
      L.taken = L.levels + 4 → s₂ = s₁.set i n (p.next L) .passed → s₂.first L.rid = none →
      Step s τ (.reply i n e) .stop ((s₂.opened (p.next L) m).kept i n (p.next L) r) (τ ++ [⟨.test i p (s.snap p) e, b⟩] ++
        [⟨.first L.prog (s₂.snap (p.next L)) (s₂.given L.prog), m⟩] ++
        [⟨.result i (p.next L) ((s₂.opened (p.next L) m).snap (p.next L)) ((s₂.opened (p.next L) m).made L.now), r⟩])
  | later i n e p (b : Prop) L s₁ s₂ r : s.runs i n = some (p, .live) → Due p.L i e → b → Took X p.L (s.tested C i p e) e (some L) s₁ →
      L.taken = L.levels + 4 → s₂ = s₁.set i n (p.next L) .passed → s₂.first L.rid ≠ none →
      Step s τ (.reply i n e) .stop (s₂.kept i n (p.next L) r) (τ ++ [⟨.test i p (s.snap p) e, b⟩] ++
        [⟨.result i (p.next L) (s₂.snap (p.next L)) (s₂.made L.now), r⟩])
  | result i n : Step s τ (.result i n) (s.results i n) s τ

variable {C C' X}
theorem path_hash {z : G.Hash} {s : Pub G} {τ τ' : Log G} {r} (h : Path (ask X z s) τ r τ') : ∃ a, s.Agrees z a ∧ r = (a, s.hashed X z a) ∧ τ' = τ := by
  obtain ⟨a, ha, rfl⟩ := path_map.1 h
  obtain ⟨hb, rfl⟩ := path_sample.1 ha
  obtain ⟨e, k⟩ := mem_ro _ hb
  exact ⟨a.1, k, by simp only [Pub.hashed, e], rfl⟩
theorem path_hashed {α : Type} {z : G.Hash} {k : Hash.Ans G z → α} {s : Pub G} {τ τ' : Log G} {r}
    (h : Path ((Prog.ask z fun a => .ret (k a) : G.Code α).serve (ask X) s) τ r τ') : ∃ a, s.Agrees z a ∧ r = (k a, s.hashed X z a) ∧ τ' = τ := by
  obtain ⟨a, t, h₁, h₂⟩ := path_serve_ask.1 h
  obtain ⟨b, x, rfl, rfl⟩ := path_hash h₁
  obtain ⟨e, rfl⟩ := path_serve_ret.1 h₂
  exact ⟨b, x, e.symm, rfl⟩
theorem took_of_path {L : G.Live} {e : G.Reply} {s : Pub G} {τ τ' : Log G} {r} (h : Path ((takeAs L e).serve (ask X) s) τ r τ') :
    Took X L s e r.1 r.2 ∧ τ' = τ := by
  cases e with
  | slices sum y =>
    simp only [takeAs] at h
    split_ifs at h with d
    · obtain ⟨n, -, h⟩ := path_serve_draw.1 h
      obtain ⟨rfl, rfl⟩ := path_serve_ret.1 h
      exact ⟨.slices sum y n fun x => absurd d x, rfl⟩
    · obtain ⟨rfl, rfl⟩ := path_serve_ret.1 h
      exact ⟨.slices sum y 0 fun _ => rfl, rfl⟩
  | notes n => obtain ⟨a, x, rfl, rfl⟩ := path_hashed h; exact ⟨.notes n a x, rfl⟩
  | level e =>
    obtain ⟨a, x, rfl, rfl⟩ := path_hashed h
    refine ⟨?_, rfl⟩
    by_cases m : Meeting L (chained L (.level e) a)
    · convert Took.meets e a x m using 1; exact if_pos m
    · convert Took.level e a x m using 1; exact if_neg m
  | echo sum => obtain ⟨a, x, rfl, rfl⟩ := path_hashed h; exact ⟨.echo sum a x, rfl⟩
  | form sum y o => obtain ⟨a, x, rfl, rfl⟩ := path_hashed h; exact ⟨.form sum y o a x, rfl⟩
  | blind e => obtain ⟨a, x, rfl, rfl⟩ := path_hashed h; exact ⟨.blind e a x, rfl⟩
  | last sum y => obtain ⟨rfl, rfl⟩ := path_serve_ret.1 h; exact ⟨.last sum y, rfl⟩
theorem path_sends {i n p} {s : Pub G} {τ τ' : Log G} {r} (h : Path (sends i n p s) τ r τ') :
    ∃ m, r = (m, s.say i n m) ∧ τ' = τ ++ [⟨.send i p (s.snap p), m⟩] := by
  obtain ⟨a, ha, rfl⟩ := path_map.1 h
  exact ⟨a, rfl, path_call.1 ha⟩
theorem path_passes {i n p} {s s' : Pub G} {τ τ' : Log G} (h : Path (passes i n p s) τ s' τ') :
    (s.first p.L.rid = none ∧ ∃ m r, s' = (s.opened p m).kept i n p r ∧ τ' = τ ++ [⟨.first p.L.prog (s.snap p) (s.given p.L.prog), m⟩] ++
      [⟨.result i p ((s.opened p m).snap p) ((s.opened p m).made p.L.now), r⟩]) ∨
    (s.first p.L.rid ≠ none ∧ ∃ r, s' = s.kept i n p r ∧ τ' = τ ++ [⟨.result i p (s.snap p) (s.made p.L.now), r⟩]) := by
  obtain ⟨s₄, t, h₃, g₂⟩ := path_bind.1 h
  obtain ⟨o, t, h₄, g₃⟩ := path_bind.1 g₂
  obtain ⟨rfl, rfl⟩ := path_pure.1 g₃
  obtain rfl := path_call.1 h₄
  by_cases f : s.first p.L.rid = none
  · rw [if_pos f] at h₃
    obtain ⟨m, h₅, rfl⟩ := path_map.1 h₃
    obtain rfl := path_call.1 h₅
    exact .inl ⟨f, m, o, rfl, rfl⟩
  · rw [if_neg f] at h₃
    obtain ⟨rfl, rfl⟩ := path_pure.1 h₃
    exact .inr ⟨f, o, rfl, rfl⟩

theorem step_of_path {c : G.Call} {s : Pub G} {τ τ' : Log G} {r} (h : Path (whole C C' X c s) τ r τ') : Step C C' X s τ c r.1 r.2 τ' := by
  cases c with
  | hash z => obtain ⟨a, x, rfl, rfl⟩ := path_hash h; exact .hash z a x
  | fix k => obtain ⟨rfl, rfl⟩ := path_pure.1 h; exact .fix k
  | store ρ l y => obtain ⟨rfl, rfl⟩ := path_pure.1 h; exact .store ρ l y
  | result i n => obtain ⟨rfl, rfl⟩ := path_pure.1 h; exact .result i n
  | draw i =>
    simp only [whole] at h
    split_ifs at h with d
    · obtain ⟨a, ha, rfl⟩ := path_map.1 h
      obtain ⟨-, rfl⟩ := path_sample.1 ha
      exact .draw i a d.1 d.2
    · obtain ⟨rfl, rfl⟩ := path_pure.1 h; exact .drawNo i d
  | start i x priv =>
    simp only [whole] at h
    split at h
    · obtain ⟨rfl, rfl⟩ := path_pure.1 h; exact .startNo i x priv fun y e => by simp_all
    · rename_i y hy
      split_ifs at h with d
      · obtain ⟨u, t, h₁, h'⟩ := path_bind.1 h
        obtain ⟨rid, a, rfl, rfl⟩ := path_hash h₁
        obtain ⟨u, t, h₂, h''⟩ := path_bind.1 h'
        obtain ⟨m, rfl, rfl⟩ := path_sends h₂
        obtain ⟨rfl, rfl⟩ := path_pure.1 h''
        exact .start i x priv y rid m _ _ hy d.1 d.2 a rfl rfl
      · obtain ⟨rfl, rfl⟩ := path_pure.1 h
        exact .startNo i x priv fun y' e => by cases hy.symm.trans e; exact d
  | reply i n e =>
    simp only [whole] at h
    split at h
    · rename_i p hp
      split_ifs at h with d
      · obtain ⟨b, t, h₁, h⟩ := path_bind.1 h
        obtain rfl := path_call.1 h₁
        split_ifs at h with hb
        · obtain ⟨⟨o, s₁⟩, t, h₂, h⟩ := path_bind.1 h
          obtain ⟨k, rfl⟩ := took_of_path h₂
          cases o with
          | none => obtain ⟨rfl, rfl⟩ := path_pure.1 h; exact .stopped i n e p b s₁ hp d hb k
          | some L =>
            by_cases w : L.taken = L.levels + 4
            · simp only [w, if_true] at h
              obtain ⟨s₃, g₁, rfl⟩ := path_map.1 h
              rcases path_passes g₁ with ⟨f, m, o, rfl, rfl⟩ | ⟨f, o, rfl, rfl⟩
              · exact .first i n e p b L s₁ _ m o hp d hb k w rfl f
              · exact .later i n e p b L s₁ _ o hp d hb k w rfl f
            · simp only [w, if_false] at h
              obtain ⟨m, rfl, rfl⟩ := path_sends h
              exact .sent i n e p b L s₁ m _ hp d hb k w rfl
        · obtain ⟨rfl, rfl⟩ := path_pure.1 h; exact .failed i n e p b hp d hb
      · obtain ⟨rfl, rfl⟩ := path_pure.1 h; exact .undue i n e p hp d
    · rename_i hp
      obtain ⟨rfl, rfl⟩ := path_pure.1 h; exact .idle i n e fun p e => hp p e

/-- Induction over Reach by steps. -/
theorem Reach.steps {I : Pub G → Log G → Prop} (h₀ : I {} []) (hs : ∀ s τ c r s' τ', Reach C C' X s τ → I s τ → Step C C' X s τ c r s' τ' → I s' τ')
    {z τ} (h : Reach C C' X z τ) : I z τ := by
  induction h with
  | start => exact h₀
  | step c w p ih => exact hs _ _ c _ _ _ w ih (step_of_path p)

end LargeTables.Engine
