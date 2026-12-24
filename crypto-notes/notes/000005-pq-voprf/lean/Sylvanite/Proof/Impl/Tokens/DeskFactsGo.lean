import Sylvanite.Proof.Impl.Tokens.DeskFactsPair
/-! A step of an object in the two worlds of `exchanged`. -/
open Aeneas Aeneas.Std sylvanite_tokens Function
namespace Sylvanite.Tok.Desk
variable {Λ : Keys.Lists} {D P : ℕ} {k : Kind} {N : ℕ → Name} {tabs : ℕ → Option (ℕ × ℕ × U8)} {T : ℕ → Finset ℕ} {s s' : Ideal Λ}
  {h n : ℕ} {op : U8} {j j' : Job} {c : accept.Config} {m : Mem}

/-- What the two clients of an object share. -/
structure Mates (x : Name) (op : U8) (B : ℕ∞) (m m' : Mem) : Prop where
  plain : x.veiled = false → m' = { m with lead := m'.lead }
  rest : x.rest = x.addr op → m'.rest = m.rest ∧ (x.blurred = false → m'.lead = m.lead)
  now : x.now = x.addr op → m'.now B = m.now B

theorem Tie.twin (x : Tie D P N tabs T s s') (op) (e : s.clients n = some (c, m)) :
    ∃ m', s'.clients ((N n).addr op) = some (c, m') ∧ Mates (N n) op ((N n).left + (T n).card) m m' := by
  obtain ⟨a, e₁, r⟩ := x.folk.rest n c m e
  obtain ⟨b, e₂, w⟩ := x.folk.now n c m e
  have : ∃ m', s'.clients ((N n).addr op) = some (c, m') := by unfold Name.addr; split; exacts [⟨_, e₂⟩, ⟨_, e₁⟩]
  obtain ⟨m', e'⟩ := this
  refine ⟨m', e', fun v => x.folk.whole v e ?_, fun z => ?_, fun z => ?_⟩
  · rw [← e']; unfold Name.addr; split; exacts [by rw [(x.folk.plain n v).1], rfl]
  · rw [z, e'] at e₁; cases e₁; exact r
  · rw [z, e'] at e₂; cases e₂; exact w

theorem addr_rest {x : Name} (e : op ≠ 0#u8) : x.rest = x.addr op := (if_neg e).symm
theorem addr_now {x : Name} (e : op = 0#u8) : x.now = x.addr op := (if_pos e).symm

theorem card_pos {T : Finset ℕ} (a : ℕ∞) (e : h ∈ T) : a + (T.card : ℕ∞) = a + (T.erase h).card + 1 := by
  rw [← Finset.card_erase_add_one e]; push_cast; rw [add_assoc]

theorem on_iff {t} (e : j.shelf = era P t % 3) (b) : j.on P t b ↔ b = false := by
  cases b <;> simp [Job.on, e]; omega

theorem bit_eq {x t m' y} {T : Finset ℕ} (p : Couple P x n op T h t j j') (w : Mates x op (x.left + T.card) m m') (i : InTime j t y) :
    bit P m' j' t y.jitter = bit P m j t y.jitter := by
  have ty := (p.kind i.1).1
  have fr := p.fresh i.1 fun e => by have := i.2.2; rw [p.is, if_pos e] at this; omega
  have r := fun e => (w.rest (addr_rest e)).1
  simp only [Mem.rest, Prod.mk.injEq] at r
  rw [p.same]
  unfold bit
  dsimp only
  split <;> rename_i z <;> try rw [z] at ty; subst ty
  case h_1 =>
    by_cases v : x.veiled = true
    swap; · rw [w.plain (by simpa using v)]; rfl
    obtain ⟨s, e⟩ := (p.veiled v).2 rfl
    have := congrFun (w.now (addr_now rfl)) j.cell
    rw [card_pos _ (e (.inr i.1))] at this
    have o := on_iff (s i.1)
    have := min_zero this
    simp only [Job.on] at o ⊢
    simp only [o, exists_eq_left, ne_eq, Fin.ext_iff, Fin.val_zero, this]
  all_goals first | rfl | exact fr _ fun _ => rfl | exact fr _ (by decide) | rw [fr .bar (by decide)] | simp [r (by decide)]

theorem lead_write (t b) : (m.write P j t b).lead = m.lead := by unfold Mem.write; split <;> rfl

theorem Tie.effect (x : Tie D P N tabs T s s') (lv : tabs h = some (n, (N n).age (op = 1#u8), op))
    (p : Couple P (N n) n op (T n) h s.now.1 j j') (e : s.clients n = some (c, m)) {m'} (e' : s'.clients ((N n).addr op) = some (c, m'))
    (w : Mates (N n) op ((N n).left + (T n).card) m m') {y} (i : InTime j s.now.1 y) {p' a b} (f : Follows j.phase p' a b) (fault β) :
    ∃ T', Tie D P N tabs T' (s.effect P k h j (c, m) fault β p') (s'.effect P k h j' (c, m') fault β p') := by
  obtain ⟨ty, us⟩ := p.kind i.1
  have it : op = 1#u8 → s.now.1 ≤ j.began + 3600 := fun e => by have := i.2.2; rw [p.is, if_pos e] at this; omega
  have fr := p.fresh i.1 it
  let T' := update T n (if j.phase = .take then (T n).erase h else T n)
  have sub : T' n ⊆ T n := by simp only [T', update_self]; split; exacts [Finset.erase_subset .., fun _ => id]
  refine ⟨T', ?_⟩
  generalize hf : j'.fresh = φ at fr
  obtain rfl : j' = { j with owner := (N n).addr op, fresh := φ } := hf ▸ p.same
  simp only [Ideal.effect, congrArg Prod.fst x.now, p.owner]
  generalize k.outputs * _ = bt
  have key (u u' : Mem) (l : u.lead = m.lead) (l' : u'.lead = m'.lead) (A : (N n).veiled = false → u' = { u with lead := m'.lead })
      (B : (N n).veiled → if op = 0#u8 then u.rest = m.rest ∧ u'.rest = m'.rest ∧
          u'.now ((N n).left + (T' n).card) = u.now ((N n).left + (T' n).card)
        else u'.rest = u.rest ∧ u.purse false = m.purse false ∧ u'.purse false = m'.purse false) :
      Folks D N (fun n => (N n).left + (T' n).card) (update s.clients n (some (c, u))) (update s'.clients ((N n).addr op) (some (c, u'))) := by
    have le : (N n).left + ((T' n).card : ℕ∞) ≤ (N n).left + (T n).card := by
      gcongr
    refine x.folk.change e e' l l' (fun y z => by simp only [T', update_of_ne z]) (fun v => by simp [x.top n v]) le ?_ ?_
    all_goals by_cases v : (N n).veiled = true
    · have B := B v
      split at B
      · split
        exacts [B.2.1.trans (((w.rest ‹_›).1).trans B.1.symm), ⟨B.1, B.2.1⟩]
      · rw [if_pos (addr_rest ‹_›)]; exact B.1
    · have v : (N n).veiled = false := by simpa using v
      rw [if_pos (by unfold Name.addr; split; exacts [(x.folk.plain n v).1.symm, rfl]), A v]; rfl
    · have B := B v
      split at B
      · rw [if_pos (addr_now ‹_›)]; exact B.2.2
      · split
        · have := now_mono (w.now ‹_›) le
          unfold Mem.now at *; rw [B.2.1, B.2.2]; exact this
        · exact B.2
    · have v : (N n).veiled = false := by simpa using v
      rw [if_pos (by unfold Name.addr; split; exacts [rfl, (x.folk.plain n v).1]), A v]; rfl
  have le : (N n).left + ((T' n).card : ℕ∞) ≤ (N n).left + (T n).card := by gcongr
  refine x.jobs lv (T' := T') ?_ ?_ ?_
  · by_cases wr : fault ≠ some false ∧ (j.phase.swaps = true → β = true)
    swap
    · simp only [if_neg wr]
      refine key m m' rfl rfl w.plain fun v => ?_
      split
      · exact ⟨rfl, rfl, now_mono (w.now (addr_now ‹_›)) le⟩
      · exact ⟨(w.rest (addr_rest ‹_›)).1, rfl, rfl⟩
    simp only [if_pos wr]
    refine key _ _ (lead_write ..) (lead_write ..) (fun v => ?_) fun v => ?_
    · rw [w.plain v]; unfold Mem.write; dsimp only; split <;> rfl
    · obtain ⟨n3, v0⟩ := p.veiled v
      split
      · subst op
        obtain ⟨sh, mem⟩ := v0 ‹_›
        have o := on_iff (sh i.1)
        have nw := w.now (addr_now ‹_›)
        unfold Mem.write
        simp only [Job.on] at o ⊢
        split <;> try (rename_i z; simp [z, Phase.op] at *; done)
        · rename_i z
          simp only [o, Mem.rest, T', update_self, z, if_true, true_and, false_and, if_false, reduceCtorEq]
          funext q
          have := congrFun nw q
          rw [card_pos _ (mem (.inr i.1))] at this
          by_cases o : q = j.cell <;> simp only [Mem.now, o, and_false, if_false]
          · subst o
            have a := (m.purse false j.cell).2; have a' := (m'.purse false j.cell).2
            simp only [Fin.ofNat, and_self, if_true]
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact min_pred this
          · exact congrFun (now_mono nw (by rw [card_pos _ (mem (.inr i.1))]; exact le_self_add)) q
        · exact ⟨rfl, rfl, now_mono nw le⟩
      · have r := (w.rest (addr_rest ‹_›)).1
        simp only [Mem.rest, Prod.mk.injEq] at r
        unfold Mem.write
        dsimp only
        split <;> first | (rename_i z; simp [← ty, z, Phase.op] at *; done) | simp [Mem.rest, r]
  · refine ⟨rfl, rfl, p.is, p.ops, fun z => ⟨(follows_op f z).1.trans ty, us⟩, fun _ _ r z => by simp only [fr r z],
      fun o _ => p.timed o i.1, fun v => ⟨(p.veiled v).1, fun o => ⟨fun _ => ((p.veiled v).2 o).1 i.1, fun z => ?_⟩⟩⟩
    have z := z.resolve_left (by simp [us])
    simp only [T', update_self, if_neg (follows_op f z).2]
    exact ((p.veiled v).2 o).2 (.inr i.1)
  · intro g q o u u' ne lg z
    refine ⟨by rw [z.same], z.owner, z.is, z.ops, z.kind, fun a b r d => ?_, z.timed, fun v => ⟨(z.veiled v).1, fun o =>
      ⟨((z.veiled v).2 o).1, fun d => ?_⟩⟩⟩
    · have sh : u'.shelf = u.shelf := by rw [z.same]
      have ow : u'.owner = (N q).addr o := by rw [z.same]
      simp only [z.fresh a b r d, sh, ow, z.owner, decide_eq_decide]
      refine and_congr_right fun _ => not_congr (and_congr_right fun _ => and_congr_left fun y => ?_)
      exact meets x p z i.1 it a b d y.1 y.2
    · have := ((z.veiled v).2 o).2 d
      simp only [T', update_apply]
      split
      · subst q; split; exacts [Finset.mem_erase.2 ⟨ne, this⟩, this]
      · exact this

end Sylvanite.Tok.Desk
