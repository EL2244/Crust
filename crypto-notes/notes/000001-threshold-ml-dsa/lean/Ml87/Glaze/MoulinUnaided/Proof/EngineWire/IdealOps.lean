import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.IdealStep
import Ml87.Glaze.Common.Tools.Prog
-- A copy of `MoulinUnaided.Proof.EngineWire.IdealOps`, cut to what is used here, with no constant changed.
/-! # The moves of the parties in both forms of the network -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine.Shared (noStr Early)
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {St St' : Task G → Crs G} {w' w : World G} {n : ℕ → Option ℕ}

def net (ρ : Rules G) (St : Task G → Crs G) (y : Moulin.Engine.Move F) (w : World G) : Prog (Top F) (Top.Reply F) (y.Reply × World G) :=
  ofCoins (Engine.Shared.answer ρ St (Engine.Shared.real ρ) y w)
theorem net_look : net (F := F) ρ St .look w = pure (w.runs.map shown, w) := rfl
theorem Alike.fours (h : Alike n w' w) (l) : Alike n { w' with fours := l } { w with fours := l } := by
  have h1 : w'.tags.map norm = w.tags.map norm := congrArg World.tags h.eq
  have h3 : w'.passed = w.passed := (congrArg World.passed h.eq :)
  exact ⟨by simp only [clean, h.runs, h1, h3], h.waits, h.final', h.final⟩
theorem Alike.passed (h : Alike n w' w) (l) : Alike n { w' with passed := l } { w with passed := l } := by
  have h1 : w'.tags.map norm = w.tags.map norm := congrArg World.tags h.eq
  have h3 : w'.fours = w.fours := (congrArg World.fours h.eq :)
  exact ⟨by simp only [clean, h.runs, h1, h3], h.waits, h.final', h.final⟩
theorem link_four (h : Alike n w' w) (d) (s s' : Crs G) :
    Link (fun r' r => r'.1 = r.1 ∧ Alike n r'.2 r.2 ∧ r.2.runs = w.runs)
      (ofCoins (w'.four (real (F := F) ρ s) d)) (ofCoins (w.four (real (F := F) ρ s') d)) := by
  have e : w'.fours = w.fours := (congrArg World.fours h.eq :)
  unfold World.four
  rw [e]
  cases w.fours.lookup d.near with
  | some g => exact .pure ⟨rfl, h, rfl⟩
  | none =>
    simp only [ofCoins_fmap]
    exact .map ((Link.refl _).mono fun _ _ x => x ▸ ⟨rfl, h.fours _, rfl⟩)
def relayed (n : ℕ → Option ℕ) (c : ℕ) (r : Seen G × World G) : (Option (Said G) × (ℕ → Option ℕ)) × World G :=
  match (r.2.runs.map shown)[c]? with
  | some (i, d, e) => ((r.1.map fun m => ⟨m.1, if n c = some 0 then some .final else e.filter (i ∈ ·.senders d.1), m.2⟩,
      update n c (if e = some .three then some 1 else (n c).map (· - 1))), r.2)
  | none => ((none, n), r.2)
theorem relay_step (c r held v y) : (relay (F := F) (.step c r held v y) n).serve (net ρ St) w =
    relayed n c <$> net (F := F) ρ St (.reply c r held y) w := by
  rw [← bind_pure_comp]
  refine congrArg (Prog.bind _) (funext fun r => ?_)
  show Prog.serve _ (match (r.2.runs.map shown)[c]? with | some (i, d, e) => _ | _ => _) _ = _
  unfold relayed
  rcases (r.2.runs.map shown)[c]? with _ | ⟨i, d, e⟩ <;> rfl
def Joint {β : Type} (r' : β × World G) (r : (β × (ℕ → Option ℕ)) × World G) : Prop := r'.1 = r.1.1 ∧ Alike r.1.2 r'.2 r.2
theorem idle_step {c} (h : Alike n w' w) (hc : ∀ a, w.runs[c]? = some a → a.wait = none) : Joint (none, w') (relayed n c (none, w)) := by
  unfold relayed
  rcases (w.runs.map shown)[c]? with _ | ⟨i, d, e⟩
  exacts [⟨rfl, h⟩, ⟨rfl, h.idle hc⟩]
theorem link_step (h : Alike n w' w) (c r held v y) :
    Link Joint (ofCoins (plain ρ s (.step c r held v y) w')) ((relay (F := F) (.step c r held v y) n).serve (net ρ St) w) := by
  rw [relay_step, ← id_map (ofCoins _)]
  refine .map (P' := Joint) ?_
  show Link _ _ (ofCoins (answer ρ noStr (real ρ noStr) (.reply c r held y) w))
  have g := h.get c
  rw [plain, answer]
  cases ha : w.runs[c]? with
  | none =>
    rw [ha, Option.map_none, Option.map_eq_none_iff] at g
    rw [g]; exact .pure (idle_step h fun a e => by rw [ha] at e; cases e)
  | some a =>
  obtain ⟨a', ha', g⟩ := Option.map_eq_some_iff.1 (ha ▸ g)
  have wt := h.waits c a' a ha' ha
  rw [ha']
  obtain ⟨i', d', x', f', r', g', q', k'⟩ := a'
  obtain ⟨i, d, x, f, r₀, g₀, q, k₀⟩ := a
  simp only [trim, Run.mk.injEq, true_and] at g
  obtain ⟨rfl, rfl, rfl, rfl, hg, hq, hk⟩ := g
  rcases q with _ | ⟨e, k⟩
  · obtain rfl := Option.map_eq_none_iff.1 hq
    exact .pure (idle_step h fun a e => by rw [ha] at e; cases e; rfl)
  rw [Option.map_some] at hq
  obtain ⟨⟨e', k''⟩, rfl, hq'⟩ := Option.map_eq_some_iff.1 hq
  obtain rfl : e' = e := (Prod.ext_iff.1 hq').1
  obtain ⟨rank, four, wt⟩ := wt _ _ _ rfl rfl
  have tests (z) : w'.Tests i' z d' ↔ w.Tests i' z d' := by rw [← clean_tests, h.eq, clean_tests]
  dsimp only at wt ⊢
  by_cases c1 : (d'.2 = [] → r.nonces i' = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length) ∧ ∀ z ∈ e', w.Tests i' z d'
  swap
  · rw [if_neg c1, if_neg (by simpa only [tests, h.length] using c1)]
    have := h.set (c := c) (left := n c) (τ' := []) (τ := []) (a' := ⟨i', d', x', f', r', g', none, k'⟩)
      (a := ⟨i', d', x', f', r₀, g₀, none, k₀⟩) (by simp [trim, hg, hk]) (fun _ _ _ _ x => by cases x) rfl nofun nofun
    rw [update_eq_self] at this
    refine .pure (idle_step this fun a e => ?_)
    rw [List.getElem?_set_self'] at e
    obtain ⟨-, -, rfl⟩ := Option.map_eq_some_iff.1 e
    rfl
  rw [if_pos c1, if_pos (by simpa only [tests, h.length] using c1)]
  have lt : c < w.runs.length := (List.getElem?_eq_some_iff.1 ha).1
  have go (g : Coin) {u' u : World G} (h : Alike n u' u) (e : u.runs = w.runs) : Link (fun a b => Joint (id a) (relayed n c b))
      (ofCoins (logged u' (Run.Leads ⟨i', d', x', f', r', g', some (e', k''), k'⟩) fun w => w.settle (real (F := F) ρ s) c
        ⟨i', (d'.1, r :: d'.2), x', f', r', if e' = some .one then if i' ∈ d'.1.new then
          y + ∑ i ∈ d'.1.old \ G.C, (u'.nearTag .one d' i).elim 0 (·.dealing i') else 0 else g', some (e', k''), k'⟩
        (k'' ⟨r.body, held, if e' = some .one then if i' ∈ d'.1.new then
          y + ∑ i ∈ d'.1.old \ G.C, (u'.nearTag .one d' i).elim 0 (·.dealing i') else 0 else g',
          if i' ∈ d'.1.old ∧ e' ∈ [some .one, some .two, some .three] then u'.coin (e'.getD .final) d' else (0, 0, 1, 0), g, none⟩)))
      (ofCoins (u.settle (real (F := F) ρ noStr) c
        ⟨i', (d'.1, r :: d'.2), x', f', if d'.2 = [] then none else r₀, if e' = some .one then
          y + ∑ i ∈ d'.1.old \ G.C, (u.nearTag .one d' i).elim 0 (·.dealing i') else g₀, some (e', k), k₀⟩
        (k ⟨r.body, held, if e' = some .one then y + ∑ i ∈ d'.1.old \ G.C, (u.nearTag .one d' i).elim 0 (·.dealing i') else g₀,
          u.coin (e'.getD .final) d', g, if d'.2 = [] then none else r₀⟩))) := by
    have hs : ∑ i ∈ d'.1.old \ G.C, (u'.nearTag .one d' i).elim 0 (·.dealing i') =
        ∑ i ∈ d'.1.old \ G.C, (u.nearTag .one d' i).elim 0 (·.dealing i') :=
      sum_congr rfl fun i _ => by rw [← clean_dealing, h.eq, clean_dealing]
    have hv (m : i' ∈ d'.1.new) : (if e' = some .one then if i' ∈ d'.1.new then
        y + ∑ i ∈ d'.1.old \ G.C, (u'.nearTag .one d' i).elim 0 (·.dealing i') else 0 else g') =
        if e' = some .one then y + ∑ i ∈ d'.1.old \ G.C, (u.nearTag .one d' i).elim 0 (·.dealing i') else g₀ := by
      simp only [if_pos m] at hg ⊢
      rw [hs, hg]
    have lt' : c < u.runs.length := by rw [e]; exact lt
    refine Link.mono (P := After' c (d'.1, r :: d'.2) (n c) n) (link_settle (s := s) (s' := noStr) (k := rank) (four := four) h lt' ?_ ?_ ?_) ?_
    rotate_left
    · exact fun _ => by simp only [Run.Leads]
    rotate_right
    · simp only [trim, Run.mk.injEq, true_and, hk, and_true]
      exact ite_congr rfl hv fun _ => rfl
    · refine wt _ _ ⟨rfl, rfl, rfl, hv, fun m => (if_pos m).trans (h.coin ?_)⟩
      have := m.2
      simp only [Opens, List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl <;> exact nofun
    · rintro a b ⟨i, e, h1, -, h2, h3⟩
      unfold relayed
      rw [h1]
      exact ⟨h2, h3⟩
  by_cases c2 : e' = some .four
  · rw [if_pos c2, if_pos c2, ofCoins_seq, ofCoins_seq]
    exact (link_four h d' s noStr).bind fun ⟨g, u'⟩ ⟨_, u⟩ ⟨rfl, h, e⟩ => go g h e
  · rw [if_neg c2, if_neg c2]
    exact go 0 h rfl
end MoulinUnaided.EngineWire
