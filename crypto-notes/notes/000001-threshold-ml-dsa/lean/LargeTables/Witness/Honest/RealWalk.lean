import LargeTables.Witness.Honest.RealValues

/-! # An honest batch as run n, over any oracle -/
noncomputable section
namespace LargeTables.Setting
open Finset Function Classical Common SeedEngine
open scoped ENNReal
variable {G : Setting} {T : Type} (o : (z : G.Hash) → T → PMF (Hash.Ans G z × T)) (C' : Finset G.H) (X : G.Profile)
abbrev hostOn : (c : G.Call) → G.Real × T → PMF (Call.Ans G c × G.Real × T) := under o (engine ∅ C' X)
/-- All but the runs and the memory stay. -/
def Same (s s' : G.Real) : Prop := s'.store = s.store ∧ s'.salts = s.salts ∧ s'.parties.hid = s.parties.hid ∧ s'.parties.known = s.parties.known
theorem Same.table {s s' : G.Real} (h : Same s s') (P) : s'.parties.table ∅ C' P = s.parties.table ∅ C' P := by simp only [Parties.table, h.2.2.1, h.2.2.2]
variable {o C' X}
/-- The memory after a reply. -/
def Live.kept (L : G.Live) (t : G.Table) (j : G.H) (m : G.Dg → G.Outs) : Option G.Live → G.Dg → G.Outs
  | some L' => if L'.taken = L.levels + 4 then update m L'.now (L'.outs t j) else m
  | none => m
theorem hostOn_reply {s : G.Real} {j : G.H} {n : ℕ} {L : G.Live} (hL : s.parties.runs j n = .live L) (e : G.Reply) (u : T)
    (prog : ∀ p ∈ (lawWith o (L.take (s.parties.table ∅ C' L.prog) j e) u).support, ∀ L' ∈ p.1, L'.prog = L.prog) :
    ∀ r ∈ (hostOn o C' X (.reply j n e) (s, u)).support, ∃ p ∈ (lawWith o (L.take (s.parties.table ∅ C' L.prog) j e) u).support,
      let t := s.parties.table ∅ C' L.prog
      r = ((L.after t j p.1).1, { s with parties := { s.parties with runs := put s.parties.runs j n (L.after t j p.1).2 }
                                         memory := update s.memory j (L.kept t j (s.memory j) p.1) }, p.2) := by
  intro r hr
  simp only [hostOn, under, engine, Parties.reply, hL, Live.step, lawWith_map, PMF.map_comp, PMF.mem_support_map_iff] at hr
  obtain ⟨p, hp, rfl⟩ := hr
  refine ⟨p, hp, ?_⟩
  have := prog p hp
  rcases p with ⟨_ | L', u'⟩
  · simp [Live.after, Live.kept, Parties.result, put]
  · have e := this L' rfl
    by_cases c : L'.taken = L.levels + 4 <;> simp [Live.after, Live.kept, Parties.result, put, c, Parties.table, e]

namespace Fixed
variable {F : G.Fixed} {M : G.Moving} {n : ℕ}
/-- All runs with the number n are live in the state M. -/
def On (C' : Finset G.H) (n : ℕ) (F : G.Fixed) (M : G.Moving) (s : G.Real) : Prop := s.parties.table ∅ C' F.P = F.t ∧ ∀ j, s.parties.runs j n = .live (F.live M j)
abbrev roundAt (n : ℕ) (F : G.Fixed) (M : G.Moving) := all fun j => call (R := Call.Ans G) (Call.reply j n (F.reply M j))
theorem round_on {s : G.Real × T} (hs : On C' n F M s.1) {N : G.H → G.Live → Prop}
    (hT : ∀ j, ∀ p ∈ (lawWith o (F.take M j) s.2).support, p.2 = s.2 ∧ ∃ L, p.1 = some L ∧ L.prog = F.P ∧ N j L) :
    ∀ r ∈ (lawWith (hostOn o C' X) (roundAt n F M) s).support, (r.2.2 = s.2 ∧ Same s.1 r.2.1) ∧
      ∀ j, ∃ L, N j L ∧ (r.1 j, r.2.1.parties.runs j n) = (F.live M j).after F.t j (some L) ∧
        r.2.1.memory j = (F.live M j).kept F.t j (s.1.memory j) (some L) := by
  refine all_inv (Q := fun u : G.Real × T => u.2 = s.2 ∧ Same s.1 u.1)
    (pre := fun j (u : G.Real × T) => u.1.parties.runs j n = .live (F.live M j) ∧ u.1.memory j = s.1.memory j)
    (post := fun j b (u : G.Real × T) => ∃ L, N j L ∧ (b, u.1.parties.runs j n) = (F.live M j).after F.t j (some L) ∧
      u.1.memory j = (F.live M j).kept F.t j (s.1.memory j) (some L)) ?_ ⟨rfl, rfl, rfl, rfl, rfl⟩ fun j => ⟨hs.2 j, rfl⟩
  rintro j ⟨u, τ⟩ q a r hr
  have t : u.parties.table ∅ C' (F.live M j).prog = F.t := (q.2.table C' _).trans hs.1
  obtain rfl : τ = s.2 := q.1
  rw [lawWith_call] at hr
  obtain ⟨p, hp, rfl⟩ := hostOn_reply a.1 _ _ (fun p hp L' e => by
    rw [t] at hp; obtain ⟨-, L, e', h, -⟩ := hT j p hp; cases e'.symm.trans e; exact h) r hr
  rw [t] at hp
  obtain ⟨e1, L, e2, -, hN⟩ := hT j p hp
  refine ⟨⟨e1, q.2⟩, ⟨L, hN, by simp only [put_self, t, e2], by simp only [update_self, t, e2]; rw [← a.2]⟩, fun l hl => ?_⟩
  simp only [put_ne _ hl, update_of_ne hl]
  exact ⟨id, fun _ => id⟩
/-- A round in which each party moves to its state in some M'. -/
theorem moved_on {s : G.Real × T} (hs : On C' n F M s.1) {N : G.H → G.Live → Prop}
    (hT : ∀ j, ∀ p ∈ (lawWith o (F.take M j) s.2).support, p.2 = s.2 ∧ ∃ L, p.1 = some L ∧ N j L) {I : G.Moving → Prop}
    (hN : ∀ L : G.H → G.Live, (∀ j, N j (L j)) → ∃ M', I M' ∧ M'.taken ≠ F.levels + 4 ∧ ∀ j, L j = F.live M' j) (hp : ∀ j L, N j L → L.prog = F.P) :
    ∀ r ∈ (lawWith (hostOn o C' X) (roundAt n F M) s).support, r.2.2 = s.2 ∧ Same s.1 r.2.1 ∧ r.2.1.memory = s.1.memory ∧
      ∃ M', I M' ∧ On C' n F M' r.2.1 ∧ r.1 = F.msgs M' := by
  intro r hr
  obtain ⟨⟨e, t⟩, h⟩ := round_on hs (N := N) (fun j p h => let ⟨a, L, b, c⟩ := hT j p h; ⟨a, L, b, hp j L c, c⟩) r hr
  choose L hL e' e₂ using h
  obtain ⟨M', i, ne, eL⟩ := hN L hL
  have e'' (j) : (r.1 j, r.2.1.parties.runs j n) = (F.msgs M' j, .live (F.live M' j)) := by rw [e' j, eL j]; exact if_neg ne
  exact ⟨e, t, funext fun j => by rw [e₂ j, eL j]; exact if_neg ne, M', i, ⟨(t.table C' _).trans hs.1, fun j => congrArg Prod.snd (e'' j)⟩,
    funext fun j => congrArg Prod.fst (e'' j)⟩
/-- The end of a batch from the state s: all have passed, and hold their outputs under the last digest. -/
def Ended (C' : Finset G.H) (n : ℕ) (F : G.Fixed) (g : G.Dg) (s s' : G.Real) : Prop := Same s s' ∧ ∃ M : G.Moving, M.now = g ∧
  F.Alg F.P.depth M.slices ∧ F.Made F.P.depth M.slices ∧ ∀ j, s'.parties.result ∅ C' j n = some (g, (F.live M j).outs F.t j) ∧
    s'.memory j = update (s.memory j) g ((F.live M j).outs F.t j)
/-- The invariant, with the form of new wires. -/
def Holds (F : G.Fixed) (M : G.Moving) : Prop := F.Inv M ∧ F.Made (min M.taken F.P.depth) M.slices
theorem last_on (ok : F.Ok) (h : F.Holds M) (hM : M.taken = F.levels + 3) {s : G.Real × T} (hs : On C' n F M s.1) :
    ∀ r ∈ (lawWith (hostOn o C' X) (roundAt n F M) s).support, r.2.2 = s.2 ∧ Ended C' n F M.now s.1 r.2.1 := by
  intro r hr
  have d : F.P.depth ≤ M.taken := by simp only [hM, levels]; omega
  obtain ⟨⟨e, t⟩, k⟩ := round_on hs (N := fun j L => L = F.live { M with taken := M.taken + 1 } j) (fun j p hp => by
    rw [take_last ok h.1 hM, mem_lawWith_pure] at hp; subst hp; exact ⟨rfl, _, rfl, rfl, rfl⟩) r hr
  refine ⟨e, t, { M with taken := M.taken + 1 }, rfl, h.1.full d, min_eq_right d ▸ h.2, fun j => ?_⟩
  obtain ⟨L, rfl, a, b⟩ := k j
  have c : (F.live { M with taken := M.taken + 1 } j).taken = (F.live M j).levels + 4 := congrArg (· + 1) hM
  refine ⟨?_, b.trans (if_pos c)⟩
  have := (congrArg Prod.snd a).trans (congrArg Prod.snd (if_pos c))
  simp only at this
  simp only [Parties.result, this]
  exact congrArg (fun y => some (M.now, Live.outs _ y j)) ((t.table C' _).trans hs.1)
theorem slices_on (ok : F.Ok) (h : F.Holds M) (c : M.taken < F.P.depth) {s : G.Real × T} (hs : On C' n F M s.1) :
    ∀ r ∈ (lawWith (hostOn o C' X) (roundAt n F M) s).support, r.2.2 = s.2 ∧ Same s.1 r.2.1 ∧ r.2.1.memory = s.1.memory ∧
      ∃ M', (F.Holds M' ∧ M'.taken = M.taken + 1 ∧ M'.now = M.now ∧ M'.seen = M.seen) ∧ On C' n F M' r.2.1 ∧ r.1 = F.msgs M' :=
  moved_on hs (N := fun j L => ∃ a, L = F.live { M with taken := M.taken + 1, slices := F.next M, note := fun _ => a } j) (fun j p hp => by
      rw [take_slices ok c, mem_lawWith_map] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      refine ⟨?_, _, rfl, _, rfl⟩
      split_ifs at hx
      exacts [(mem_lawWith_sample.1 hx).2, congrArg Prod.snd (mem_lawWith_pure.1 hx)])
    (fun L hL => by
      choose a ha using hL
      refine ⟨{ M with taken := M.taken + 1, slices := F.next M, note := a }, ⟨⟨h.1.slices ok c a, ?_⟩, rfl, rfl, rfl⟩, by simp only [levels]; omega, ha⟩
      have := h.2; rw [min_eq_left c.le] at this
      simpa only [min_eq_left (show M.taken + 1 ≤ F.P.depth from c)] using made_next ok this)
    (by rintro j L ⟨a, rfl⟩; rfl)
/-- From the notes on, all parties make one call, and move unless the answer is bad. -/
theorem stage (ok : F.Ok) (h : F.Holds M) (c : F.P.depth ≤ M.taken) (d : M.taken < F.levels + 3) :
    (M.taken = F.levels ∧ (∀ j, F.take M j = (fun a => some (F.live { M with taken := M.taken + 1, formCoins := a } j)) <$> call (Hash.form M.now)) ∧
      ∀ a, F.Holds { M with taken := M.taken + 1, formCoins := a }) ∨
    ∃ (e : G.Pub) (bad : G.Dg × G.Coins → Prop), (∀ j, F.take M j = (fun a => if bad a then none else some (F.live (chained M e a) j)) <$>
      call (Hash.chain M.seen.length M.now e)) ∧ (∀ a, F.Holds (chained M e a)) ∧ ((∃ y, e = .blind y) ↔ M.taken = F.levels + 2) ∧ M.taken ≠ F.levels ∧
      ∀ a, bad a → F.P.depth < M.taken ∧ M.taken < F.levels ∧ ∃ ρ ∈ F.P.rings, Meets (G.kind ρ).node (a.2 ρ).2 := by
  have e : F.levels = F.P.depth + 1 + F.P.height := rfl
  have made {M' : G.Moving} (a : M'.taken = M.taken + 1) (b : M'.slices = M.slices) : F.Made (min M'.taken F.P.depth) M'.slices := by
    have := h.2; rw [min_eq_right c] at this; rw [min_eq_right (by omega), b]; exact this
  rcases c.eq_or_lt with c | c
  · exact .inr ⟨.notes M.note, fun _ => False, by simpa using take_notes ok c.symm, fun a => ⟨h.1.notes ok c.symm _ a, made rfl rfl⟩,
      ⟨fun ⟨_, x⟩ => (nomatch x), by omega⟩, by omega, nofun⟩
  rcases lt_trichotomy M.taken F.levels with k | k | k
  · exact .inr ⟨.level (levelSum F M), fun a => ∃ ρ ∈ F.P.rings, M.seen.length ≤ (F.P.blocks ρ).length ∧ Meets (G.kind ρ).node (a.2 ρ).2,
      fun j => by convert take_level ok c k j, fun a => ⟨h.1.level ok c k a, made rfl rfl⟩, ⟨fun ⟨_, x⟩ => (nomatch x), by omega⟩, by omega,
      fun a ⟨ρ, x, _, y⟩ => ⟨c, k, ρ, x, y⟩⟩
  · exact .inl ⟨k, take_echo ok k, fun a => ⟨h.1.echo k a, made rfl rfl⟩⟩
  rcases (by omega : M.taken = F.levels + 1 ∨ M.taken = F.levels + 2) with m | m
  · exact .inr ⟨formReply F M, fun _ => False, by simpa using take_form ok h.1 m, fun a => ⟨h.1.form ok m a, made rfl rfl⟩,
      ⟨fun ⟨_, x⟩ => (nomatch x), by omega⟩, by omega, nofun⟩
  · exact .inr ⟨.blind (blindReply F M), fun _ => False, by simpa using take_blind ok m, fun a => ⟨h.1.blind ok m a, made rfl rfl⟩,
      ⟨fun _ => m, fun _ => ⟨_, rfl⟩⟩, by omega, nofun⟩
theorem message_blind (L : G.Live) (t j) (d : 2 ≤ L.prog.depth) : (∃ a, L.message t j = .blind a) ↔ L.taken = L.levels + 2 := by
  have e : L.levels = L.prog.depth + 1 + L.prog.height := rfl
  simp only [Live.message]
  split_ifs <;> (constructor <;> intro k <;> first | omega | exact ⟨_, rfl⟩ | (obtain ⟨_, k⟩ := k; cases k))
/-- A reply to Blind comes in its round only. -/
theorem reply_blind (ok : F.Ok) (j : G.H) : (∃ y, F.reply M j = .blind y) ↔ M.taken = F.levels + 2 := by
  refine Iff.trans ?_ (message_blind (F.live M j) F.t j ok.good.depth)
  show _ ↔ ∃ a, F.msgs M j = .blind a
  cases e : F.msgs M j <;> simp [reply, Program.answer, e]
end Fixed
end LargeTables.Setting
