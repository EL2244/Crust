import MoulinHelped.Proof.LinkFindTotalHalf
open Common.Hop MoulinHelped.Fast
noncomputable section
namespace MoulinHelped.ByteBlame.Finding.Total
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Place MoulinHelped.ByteBlame.Road
open Common.Hop (avg_le_avg fixed_map fixed_pure val_ret val_draw val_ask)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open Common.Hop (val)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {g : Fixed} {T : Table G} {x : Vault G} {σ : Place.Half G} {e : ℕ}

def First (x : Vault G) (e : ℕ) (l : Link G) (r : Broadcast G) : Prop := ∃ p, x = .step l r p ∧ l.runBelow = .inl e ∧ l.n = 1
theorem note_firsts (μ : Watch G) (z s) (x : Vault G) (y) : (∃ e l r, First x e l r ∧ (μ.note z s x y).firsts = (e, ridOf l.task r, l) :: μ.firsts) ∨
    (∀ e l r, ¬ First x e l r) ∧ (μ.note z s x y).firsts = μ.firsts := by
  cases x with
  | step l r p =>
    cases e : l.runBelow with
    | inr e' => exact .inr ⟨(by rintro _ _ _ ⟨_, ⟨⟩, u, -⟩; rw [e] at u; cases u), by simp only [Watch.note, e, Sum.elim_inr]⟩
    | inl e' =>
      by_cases n : l.n = 1
      · exact .inl ⟨e', l, r, ⟨p, rfl, e, n⟩, by simp only [Watch.note, e, Sum.elim_inl, if_pos n]⟩
      · exact .inr ⟨by rintro _ _ _ ⟨_, ⟨⟩, -, u⟩; exact n u, by simp only [Watch.note, e, Sum.elim_inl, if_neg n]; split_ifs <;> rfl⟩
  | sec x => exact .inr ⟨by rintro _ _ _ ⟨_, ⟨⟩, -⟩, by cases x <;> rfl⟩
  | _ => exact .inr ⟨by rintro _ _ _ ⟨_, ⟨⟩, -⟩, rfl⟩
structure After (σ : Place.Half G) (x : Vault G) (r : x.Reply × Place.Half G) : Prop where
  watch : r.2.2 = σ.2.note σ.1.1 σ.1.2.1 x r.1
  moves : Moves' σ.1.1 r.2.1.1
  tabs : (r.2.1.2.2 = σ.1.2.2 ∨ ∃ J T, ¬ Keyed J ∧ r.2.1.2.2 = (J, T) :: σ.1.2.2) ∧
      (∀ e l c, First x e l c → (σ.1.2.2.lookup (ridOf l.task c)).isSome) ∨
    ∃ e l c T, First x e l c ∧ r.2.1.2.2 = (ridOf l.task c, T) :: σ.1.2.2
  step : ∀ l c p e, x = .step l c p → l.runBelow = .inl e → ∀ a ∈ σ.1.1.1.runs[e]?, ∀ a' ∈ r.2.1.1.1.runs[e]?,
    (a'.wait = none ∨ a'.transcript.past.length = a.transcript.past.length + 1) ∧ ((∃ y, a.heard c p = some (.inr y)) → a'.transcript.past.length = a.transcript.past.length + 1)
  stop : ∀ l e, x = .abort l → l.runBelow = .inl e → ∀ a' ∈ r.2.1.1.1.runs[e]?, a'.wait = none
theorem padTabs_leaves (l : Link G) (t : Linking.Tabs G) :
    Leaves (fun y => y.1 = t ∨ ∃ J T, ¬ Keyed J ∧ y.1 = (J, T) :: t) (padTabs l t) := by
  unfold padTabs; split_ifs
  all_goals first | exact .inl rfl | (rw [map_pure]; exact .inl rfl) |
    (rw [Functor.map_map]; exact leaves_map _ fun _ => .inr ⟨_, _, fun h => h rfl, rfl⟩)
theorem rr_short_mono {y : StepCall G} (sy : y matches .fastSign .. | .fastNext ..) (z : GameState G) (s t)
    {H H' : y.Reply × GameState G × HiddenStore G × Linking.Tabs G → ℝ≥0∞}
    (u : ∀ b (w : GameState G) tabs, w.1 = z.1 → (tabs = t ∨ ∃ J T, ¬ Keyed J ∧ tabs = (J, T) :: t) → H (b, w, s, tabs) ≤ H' (b, w, s, tabs)) :
    rr k g x (bare y) (z, s, t) H ≤ rr k g x (bare y) (z, s, t) H' := by
  have world (q : StepCall G) (hq : q matches .fastSign .. | .fastNext ..) : Leaves (fun r => r.2.1 = z.1) (q.answer z) := by
    obtain ⟨w, s⟩ := z
    rcases q with _ | _ | _ | _ | _ <;> first | exact leaves_map _ fun _ => rfl | cases hq
  unfold rr bare; rw [serve_one]
  rcases y with _ | _ | _ | ⟨c, ts, msg, v⟩ | ⟨c, r, v⟩
  iterate 3 cases sy
  all_goals
    simp only [filled]
    rcases shortOf x with _ | ⟨l, e, q⟩
    · simp only [Option.elim, fixed_pure, avg_pure]; exact u _ _ _ rfl (.inl rfl)
    · simp only [Option.elim, fixed_bind, fixed_map, fixed_onOra, avg_bind', Key.avg_map]
      exact avg_le_avg fun y my => avg_le_avg fun r mr => u _ _ _ (leaves_fixed _ (world _ rfl) r mr) (leaves_fixed _ (padTabs_leaves l t) y my)
theorem tabs_same {t t' : Linking.Tabs G} {J : SessionId G} (h : t' = t ∨ ∃ J' T, ¬ Keyed J' ∧ t' = (J', T) :: t) (hJ : Keyed J) :
    t'.lookup J = t.lookup J := by
  rcases h with rfl | ⟨J', T, n, rfl⟩
  · rfl
  · rw [List.lookup_cons, beq_false_of_ne (fun e : J = J' => n (by rw [← e]; exact hJ))]
theorem law_mono {Φ Ψ} (h : ∀ r, After σ x r → Φ r ≤ Ψ r) : avg (onH k g x σ) Φ ≤ avg (onH k g x σ) Ψ := by
  obtain ⟨⟨z, s, t⟩, μ⟩ := σ
  simp only [law_eq]
  have bare' {y : StepCall G} (n : ¬ y matches .reply .. | .fastSign .. | .fastNext ..) {P} (e : Leaves P (y.answer z)) (H H')
      (u : ∀ r, P r → H (r.1, r.2, s, t) ≤ H' (r.1, r.2, s, t)) : rr k g x (bare y) (z, s, t) H ≤ rr k g x (bare y) (z, s, t) H' := by
    simp only [rr_bare n]; exact avg_le_avg fun r m => u r (leaves_fixed _ e r m)
  have loc {β : Type} {q : MoulinHelped.Low G β} (u : Local k g x q) (z s H H') (v : ∀ b s', H (b, z, s', t) ≤ H' (b, z, s', t)) :
      rr k g x q (z, s, t) H ≤ rr k g x q (z, s, t) H' := by
    obtain ⟨ν, e⟩ := u s; simp only [e]; exact avg_mono _ fun y => v ..
  have nf {y : Vault G} (u : ∀ l r p, y ≠ .step l r p) : ∀ e l c, First y e l c → (t.lookup (ridOf l.task c)).isSome :=
    fun _ _ _ ⟨_, v, _⟩ => (u _ _ _ v).elim
  cases x with
  | ora o => exact bare' (by simp) (move_after _ z) _ _ fun r u => h _ ⟨rfl, .of_eq u, .inl ⟨.inl rfl, nf nofun⟩, nofun, nofun⟩
  | count =>
    simp only [Vault.answer, rr_map]
    exact bare' (by simp) (move_look z) _ _ fun r u => h _ ⟨rfl, .of_eq u, .inl ⟨.inl rfl, nf nofun⟩, nofun, nofun⟩
  | look =>
    simp only [Vault.answer, rr_map]
    exact bare' (by simp) (move_after _ z) _ _ fun r u => h _ ⟨rfl, .of_eq u, .inl ⟨.inl rfl, nf nofun⟩, nofun, nofun⟩
  | start j t => exact bare' (by simp) (start_moves z _ _) _ _ fun r u => h _ ⟨rfl, u, .inl ⟨.inl rfl, nf nofun⟩, nofun, nofun⟩
  | sign => exact bare' (by simp) (move_after _ z) _ _ fun r u => h _ ⟨rfl, .of_eq u, .inl ⟨.inl rfl, nf nofun⟩, nofun, nofun⟩
  | peek => exact bare' (by simp) (move_after _ z) _ _ fun r u => h _ ⟨rfl, .of_eq u, .inl ⟨.inl rfl, nf nofun⟩, nofun, nofun⟩
  | fastSign l c ts msg =>
    simp only [Vault.answer, rr_bind]
    refine loc (by rw [Link.pads_eq]; exact local_map _ (Link.local_pads _)) _ _ _ _ fun v s' => ?_
    exact rr_short_mono rfl z s' t fun b w tabs hw ht => h _ ⟨rfl, .of_eq hw, .inl ⟨ht, nf nofun⟩, nofun, nofun⟩
  | sec y => exact loc (.safely y) _ _ _ _ fun _ _ => h _ ⟨rfl, .of_eq rfl, .inl ⟨.inl rfl, nf nofun⟩, nofun, nofun⟩
  | audit l b => exact loc (local_seeds _ _ _) _ _ _ _ fun _ _ => h _ ⟨rfl, .of_eq rfl, .inl ⟨.inl rfl, nf nofun⟩, nofun, nofun⟩
  | owed l => exact loc (local_repad l) _ _ _ _ fun _ _ => h _ ⟨rfl, .of_eq rfl, .inl ⟨.inl rfl, nf nofun⟩, nofun, nofun⟩
  | abort l =>
    cases e : l.runBelow with
    | inr e' =>
      simp only [Vault.answer, e, rr_pure]
      exact h _ ⟨rfl, .of_eq rfl, .inl ⟨.inl rfl, nf nofun⟩, nofun, by rintro _ _ ⟨⟩ u; rw [e] at u; cases u⟩
    | inl e' =>
      simp only [Vault.answer, e, rr_bind]
      refine bare' (by simp) (stop_moves z e') _ _ fun r u => ?_
      have A (b s') : After ((z, s, t), μ) (.abort l) (b, (r.2, s', t), μ.note z s (.abort l) b) :=
        ⟨rfl, u.1, .inl ⟨.inl rfl, nf nofun⟩, nofun, by rintro _ _ ⟨⟩ v; cases e.symm.trans v; exact u.2⟩
      obtain ⟨y, z'⟩ := r
      cases y with
      | disclosed keys d => exact loc (local_shown l keys d) _ _ _ _ fun b s' => h _ (A b s')
      | _ => simp only [rr_pure]; exact h _ (A none s)
  | step l r p =>
    cases e : l.runBelow with
    | inr e' =>
      simp only [Vault.answer, e, Sum.elim_inr]
      split_ifs with sh
      · simp only [rr_bind]
        refine loc (by rw [Link.pads_eq]; exact local_map _ (Link.local_pads _)) _ _ _ _ fun v s' => ?_
        exact rr_short_mono rfl z s' t fun b w tabs hw ht => h _ ⟨rfl, .of_eq hw,
          .inl ⟨ht, by rintro _ _ _ ⟨_, ⟨⟩, v, -⟩; rw [e] at v; cases v⟩, (by rintro _ _ _ _ ⟨⟩ v; rw [e] at v; cases v), nofun⟩
      exact bare' (by simp) (next_world _ _ _ z) _ _ fun r u => h _ ⟨rfl, .of_eq u,
        .inl ⟨.inl rfl, by rintro _ _ _ ⟨_, ⟨⟩, v, -⟩; rw [e] at v; cases v⟩, (by rintro _ _ _ _ ⟨⟩ v; rw [e] at v; cases v), nofun⟩
    | inl e' =>
      obtain ⟨ν, hν⟩ := step_half (k := k) (g := g) (r := r) (p := p) e s
      erw [hν, hν]
      refine avg_mono _ fun y => ?_
      simp only [rr_reply, heed]
      refine avg_le_avg fun t' m => avg_mono _ fun d => avg_mono _ fun v => avg_le_avg fun b mb => ?_
      have u := leaves_fixed _ (reply_moves z e' r _ _ v) b mb
      refine h _ ⟨rfl, u.1, ?_, by rintro _ _ _ _ ⟨⟩ w; cases e.symm.trans w; exact u.2, nofun⟩
      split_ifs at m with c
      · obtain ⟨T, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact .inr ⟨e', l, r, T, ⟨p, rfl, e, c.1⟩, rfl⟩
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 m
        exact .inl ⟨.inl rfl, by rintro _ _ _ ⟨_, ⟨⟩, -, n⟩; exact Option.isSome_iff_ne_none.2 fun w => c ⟨n, w⟩⟩
structure Inv (σ : Place.Half G) : Prop where
  born : Born σ.1.1
  ent : ∀ y ∈ σ.2.firsts, y.2.1.1 = y.2.2.task ∧ ∃ a ∈ σ.1.1.1.runs[y.1]?, a.party = y.2.2.party ∧ 1 ≤ a.transcript.past.length
  once : ∀ y ∈ σ.2.firsts, ∀ y' ∈ σ.2.firsts, y.1 = y'.1 → y = y'
  keyed : ∀ y ∈ σ.2.firsts, Keyed y.2.1
  tabs : ∀ J, Keyed J → ((σ.1.2.2.lookup J).isSome ↔ ∃ y ∈ σ.2.firsts, y.2.1 = J)
theorem Inv.lt (i : Inv σ) : ∀ y ∈ σ.2.firsts, y.1 < σ.1.1.1.runs.length := fun y m =>
  let ⟨_, _, h, _⟩ := i.ent y m; (List.getElem?_eq_some_iff.1 h).1
variable {r : x.Reply × Place.Half G}
theorem After.steps (A : After σ x r) (n : ¬ r.2.2.misstep) : ¬ σ.2.misstep ∧ σ.2.Steps σ.1.1 x := by
  rw [A.watch] at n; simpa [Watch.note] using n
theorem first_run {l c} (f : First x e l c) (st : σ.2.Steps σ.1.1 x) : ∃ a ∈ σ.1.1.1.runs[e]?, a.wait.isSome ∧ a.party = l.party ∧
    a.transcript.task = l.task ∧ a.transcript.past = [] ∧ ∀ p, x = .step l c p → ∃ y, a.heard c p = some (.inr y) := by
  obtain ⟨p, rfl, h, n⟩ := f
  simp only [Watch.Steps, h, Sum.elim_inl] at st
  obtain ⟨a, ha, w, s, t, -, len, hear, -⟩ := st
  exact ⟨a, ha, w, s, t, List.length_eq_zero_iff.1 (by omega), by rintro _ ⟨⟩; exact hear (by omega)⟩
theorem first_ok {l c} (f : First x e l c) (st : σ.2.Steps σ.1.1 x) : l.task.Ok := by
  obtain ⟨p, rfl, h, -⟩ := f
  simp only [Watch.Steps, h, Sum.elim_inl] at st
  obtain ⟨a, -, -, -, -, ok, -⟩ := st
  exact ok
theorem Inv.new (i : Inv σ) {l c} (f : First x e l c) (st : σ.2.Steps σ.1.1 x) : ∀ y ∈ σ.2.firsts, y.1 ≠ e := fun y m u => by
  obtain ⟨a, ha, -, -, -, p, -⟩ := first_run f st
  obtain ⟨-, a', ha', -, n⟩ := i.ent y m
  rw [u] at ha'; cases ha.symm.trans ha'; simp [p] at n
theorem Inv.next (i : Inv σ) (A : After σ x r) (n : ¬ r.2.2.misstep) : Inv r.2 := by
  obtain ⟨-, st⟩ := A.steps n
  have old (y) (m : y ∈ σ.2.firsts) : y.2.1.1 = y.2.2.task ∧ ∃ a ∈ r.2.1.1.1.runs[y.1]?, a.party = y.2.2.party ∧ 1 ≤ a.transcript.past.length := by
    obtain ⟨u, a, ha, s, l⟩ := i.ent y m; obtain ⟨a', ha', s', -, v⟩ := A.moves.1 _ a ha
    refine ⟨u, a', ha', s'.trans s, ?_⟩
    rcases v with rfl | v | v
    exacts [l, v.2 ▸ l, by omega]
  have one {e l c e' l' c'} (f : First x e l c) (f' : First x e' l' c') : l' = l ∧ c' = c := by
    obtain ⟨_, rfl, -⟩ := f; obtain ⟨_, ⟨⟩, -⟩ := f'; exact ⟨rfl, rfl⟩
  rcases note_firsts σ.2 σ.1.1 σ.1.2.1 x r.1 with ⟨e, l, c, f, F⟩ | ⟨nf, F⟩ <;> rw [← A.watch] at F
  · have new := i.new f st
    refine ⟨A.moves.2 i.born, ?_, ?_, ?_, fun J hJ => ?_⟩ <;> rw [F]
    · refine List.forall_mem_cons.2 ⟨⟨rfl, ?_⟩, old⟩
      obtain ⟨a, ha, -, s, -, -, hear⟩ := first_run f st; obtain ⟨a', ha', s', -⟩ := A.moves.1 _ a ha
      obtain ⟨p, ex, h, -⟩ := f
      exact ⟨a', ha', s'.trans s, by have := (A.step l c p e ex h a ha a' ha').2 (hear p ex); omega⟩
    · intro y m y' m' u
      rcases List.mem_cons.1 m with rfl | m <;> rcases List.mem_cons.1 m' with rfl | m'
      exacts [rfl, (new _ m' u.symm).elim, (new _ m u).elim, i.once y m y' m' u]
    · exact List.forall_mem_cons.2 ⟨keyed_rid c (first_ok f st).2.1, i.keyed⟩
    · simp only [List.mem_cons, exists_eq_or_imp, ← i.tabs J hJ]
      rcases A.tabs with ⟨u, v⟩ | ⟨e', l', c', T, f', u⟩
      · rw [tabs_same u hJ]; exact ⟨.inr, fun w => w.elim (· ▸ v e l c f) id⟩
      rw [u]
      · obtain ⟨rfl, rfl⟩ := one f f'
        rw [List.lookup_cons]; by_cases w : J = ridOf l'.task c'
        · simp [w]
        · simp [beq_false_of_ne w, Ne.symm w]
  · refine ⟨A.moves.2 i.born, F ▸ old, F ▸ i.once, F ▸ i.keyed, fun J hJ => ?_⟩
    rcases A.tabs with ⟨u, -⟩ | ⟨e', l', c', T, f', -⟩
    exacts [by rw [tabs_same u hJ, F]; exact i.tabs J hJ, (nf _ _ _ f').elim]
end MoulinHelped.ByteBlame.Finding.Total
