import Ml87.Glaze.Groups.Proof.Argument.Argues.Ends
-- A copy of `Ml87.Glaze.Joined.Proof.Argument.Argues.Join` for keys on small groups.
/-! # List, Toss, Link, the pass and Prove in the two worlds with the board -/
noncomputable section
namespace Glaze.Game.Joined.Arguing
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest Common.Hop Glaze.Game.Argument.Host Matrix
open Finset hiding image

section Loops
variable {Q Q' α δ δ' σ τ ι : Type} {R : Q → Type} {R' : Q' → Type}
theorem each_eq_fold {n : ℕ} (f : Fin n → Prog Q R α) (v : Fin n → α) :
    each n f = (List.finRange n).foldlM (fun v j => update v j <$> f j) v := by
  induction n with
  | zero => exact congrArg pure (Subsingleton.elim _ _)
  | succ n ih =>
    have (l : List (Fin n)) (a : α) (v : Fin n → α) : l.foldlM (fun (v : Fin (n + 1) → α) j => update v j.succ <$> f j.succ) (Fin.cons a v) =
        (Fin.cons a · : _ → Fin (n + 1) → α) <$> l.foldlM (fun v j => update v j <$> f j.succ) v := by
      induction l generalizing v with
      | nil => rfl
      | cons j l ih => simp only [List.foldlM_cons, bind_map_left, _root_.map_bind, ← Fin.cons_update, ih]
    rw [List.finRange_succ, List.foldlM_cons, each_succ, bind_map_left]
    congr 1; funext a
    rw [List.foldlM_map, ← Fin.cons_self_tail v, Fin.update_cons_zero, this, ← ih, bind_pure_comp]
/-- Two loops over one list, with an invariant that reads the part of the list that is left. -/
theorem tied_fold {H : (x : Q) → σ → PMF (R x × σ)} {H' : (x : Q') → τ → PMF (R' x × τ)} {f : δ → ι → Prog Q R δ} {f' : δ' → ι → Prog Q' R' δ'}
    {I : List ι → δ × σ → δ' × τ → Prop}
    (step : ∀ j l u u', I (j :: l) u u' → Tied (I l) (lawWith H (f u.1 j) u.2) (lawWith H' (f' u'.1 j) u'.2)) (l : List ι) {u u'}
    (h : I l u u') : Tied (I []) (lawWith H (l.foldlM f u.1) u.2) (lawWith H' (l.foldlM f' u'.1) u'.2) := by
  induction l generalizing u u' with
  | nil => exact Coupled.pure h
  | cons j l ih => simp only [List.foldlM_cons, lawWith_seq]; exact (step j l u u' h).seq fun _ _ => ih
end Loops

attribute [local irreducible] boarding board Desk.made Desk.opening Desk.tying Desk.look
variable {Γ : Setting} {S : Session Γ} {g : Fixed Γ} {C : Finset (Party Γ.ρ)} {k : Public} {i : Party Γ.ρ} {run Qa Qs : ℕ} {w log : Log (scheme₂ Γ realTest S)}
  {st state : Party Γ.ρ → State₂ Γ} {z : S.State} {o : Own} {b : Board Γ} {n : Noted Γ} {d : Desk Γ} {os : Party Γ.ρ → Option Evidence} {id : Sid}
theorem law_ses {α σ : Type} (H : (x : Ask₂ Γ) → σ → PMF (x.Ans × σ)) (x : Run Γ) (f : x.Ans → Asks Γ α) (s) :
    lawWith H (ses x >>= f) s = (H (.inl x) s).bind fun r => lawWith H (f r.1) r.2 := rfl
theorem law_post {α σ : Type} (H : (x : Ask₂ Γ) → σ → PMF (x.Ans × σ)) (x : Post Γ) (f : x.Ans → Asks Γ α) (s) :
    lawWith H (bind (α := no_index x.Ans) (post x) f) s = (H (.inr x) s).bind fun r => lawWith H (f r.1) r.2 := rfl
theorem law_post' {σ : Type} (H : (x : Ask₂ Γ) → σ → PMF (x.Ans × σ)) (x : Post Γ) (s) : lawWith (α := no_index x.Ans) H (post x) s = H (.inr x) s := lawWith_call ..
theorem Begins.join {T B} (h : Begins C k i run Qa Qs log st state (.list id T B) o n d) : Claim g C k i run Qa Qs w log st state os (.list id T B) z o d b := by
  by_cases m : Joins i (state i) id T B
  swap; · exact h.quiet rfl (by rw [join_still m]; exact trivial)
  rw [Claim, show beforeStep i (st i) os d (.list id T B) = pure (.list id T B, d) from rfl, pure_bind,
    law_rest h.late h.bad h.honest (h.allows _ (.inl rfl)), closing, join_form m, law_ses, law_ses, asked, loose, PMF.bind_map, PMF.bind_map, PMF.bind_bind]
  refine Tied.both _ fun ⟨c, z'⟩ hc => ?_
  rcases c with _ | c
  · exact h.tail (os := os) (p := pure _) (.inl rfl) (fun _ => rfl) rfl trivial
  simp only [Function.comp, Option.elim_some, lawWith_sample_seq, PMF.bind_bind]
  refine Tied.both _ fun e _ => Tied.both _ fun ν _ => ?_
  simp only [law_post, lawWith_sample_seq, lawWith_pure, loose, asked, sized, reduceCtorEq, if_false, show B.bare.K = B.K from rfl]
  rw [board_commit]
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, afterLaw]
  rw [update_self]
  refine Tied.both _ fun x _ => ?_
  rw [PMF.bind_comm]; refine Tied.both _ fun a _ => Tied.both _ fun d' hd => ?_
  obtain ⟨f, e₁, e₂, e₃, e₄⟩ := mem_made hd
  refine Coupled.pure ⟨_, .inl rfl, rfl, rfl, fun id' p q => ?_, fun id' l hl => ?_⟩ <;> rw [e₁]
  · by_cases e' : id' = id
    · subst e'
      obtain rfl := Option.some_inj.1 ((update_self id' _ (st i).2).symm.trans q)
      exact ⟨f, update_self .., e₂, e₃, e₄⟩
    · rw [update_of_ne (by simpa using e')]; exact h.faces id' p ((update_of_ne e' ..).symm.trans q)
  · exact update_of_ne (by simp [hl]) ..

/-- The board after the lists of the members in `L` are accepted. -/
def taken (T : Finset (Party Γ.ρ)) (id : Sid) (lines : Party Γ.ρ → Listed) (b : Board Γ) (L : List (Party Γ.ρ)) : Board Γ :=
  L.foldl (fun b l => if l ∈ T then acceptAs b id l (lines l) else b) b
theorem bind_taken {T lines l x y u} (L : List (Party Γ.ρ)) (h : l ∉ L) (b : Board Γ) : bindAs (taken T id lines b L) id l x y u = taken T id lines (bindAs b id l x y u) L := by
  induction L generalizing b with
  | nil => rfl
  | cons j L ih =>
    refine (ih (fun c => h (.tail _ c)) _).trans (congrArg (taken T id lines · L) ?_)
    dsimp only; split
    · exact bind_accept b id (fun e => h (by rw [e]; exact .head _)) ..
    · rfl
theorem law_taken {T lines} (L : List (Party Γ.ρ)) (v b) : ∃ v', lawWith (asked (S := S) C i) (L.foldlM (fun (v : Party Γ.ρ → Unit) l =>
    update v l <$> if l ∈ T then post (.accept id l (lines l)) else pure ()) v) (z, b) = .pure (v', z, taken T id lines b L) := by
  induction L generalizing v b with
  | nil => exact ⟨v, rfl⟩
  | cons j L ih =>
    rw [List.foldlM_cons, lawWith_seq, lawWith_map, taken, List.foldl_cons]
    split
    · simp only [law_post', asked, board_take, PMF.pure_map, PMF.pure_bind]; exact ih ..
    · simp only [lawWith_pure, PMF.pure_map, PMF.pure_bind]; exact ih ..
theorem Begins.toss {lines} (h : Begins C k i run Qa Qs log st state (.toss id lines) o n d) : Claim g C k i run Qa Qs w log st state os (.toss id lines) z o d b := by
  by_cases m : ∃ p, (state i).2 id = some p ∧ Tosses i p lines
  swap
  · refine h.quiet ?_ (by rw [toss_still fun p e n => m ⟨p, e, n⟩]; exact trivial)
    simp only [beforeStep]
    cases e : (st i).2 id; · rfl
    obtain ⟨p, e₁, f⟩ := h.shadow.back e
    obtain ⟨f₁, f₂, f₃, -, -, -, -, -, f₉⟩ := face_eq f
    rw [Option.elim_some, if_neg fun c => m ⟨p, e₁, by omega, f₃ ▸ c.2.1, f₁ ▸ f₂ ▸ c.2.2⟩]; rfl
  obtain ⟨p, e, m⟩ := m
  obtain ⟨q, e', f⟩ := h.shadow.of e
  obtain ⟨f₁, f₂, f₃, -, -, -, -, -, f₉⟩ := face_eq f
  have c : q.step = 1 ∧ lines i = q.own ∧ ∀ l ∈ q.set, (lines l).nodes.length = q.order.blocks := ⟨by have := m.1; omega, f₃ ▸ m.2.1, f₁ ▸ f₂ ▸ m.2.2⟩
  rw [Claim, toss_form e m, lawWith_seq, forMembers, each_eq_fold _ fun _ => ()]
  simp only [beforeStep, e', Option.elim_some, if_pos c, bind_map_left]
  rw [lawWith_seq, f₁, f₂, ← (h.sound.round id p e).length]
  refine Tied.seq (tied_fold (u := (_, _)) (u' := (_, _)) (I := fun L u u' => ∃ P b', P ++ L = List.finRange _ ∧ u.2.1 = (z, o, none) ∧
    u' = (u.2.2.1, ⟨log, state, z, b'⟩) ∧ u.2.2.2 = taken p.set id lines b' P ∧ u.2.2.1.faked = d.faked) ?_ _ ⟨[], b, rfl, rfl, rfl, rfl, rfl⟩) ?_
  · rintro j L ⟨v, _, d', _⟩ _ ⟨P, b', a₀, rfl, rfl, rfl, a₁⟩
    have new : j ∉ P := fun c => (List.nodup_append.1 (a₀ ▸ List.nodup_finRange _)).2.2 j c j (.head _) rfl
    have nxt (b) : taken p.set id lines b (P ++ [j]) = if j ∈ p.set then acceptAs (taken p.set id lines b P) id j (lines j) else taken p.set id lines b P :=
      List.foldl_concat ..
    by_cases hj : j ∈ p.set
    · simp only [if_pos hj, lawWith_map, law_post', loose, lawWith_seq, law_look, PMF.bind_map]
      rw [board_accept, PMF.map_comp, PMF.map_comp]
      refine Tied.both _ fun x hx => ?_
      simp only [Function.comp, law_board g Qa Qs h.bad, board_bind, PMF.pure_map, PMF.pure_bind, lawWith_pure]
      exact Coupled.pure ⟨P ++ [j], _, by simpa using a₀, rfl, rfl, by rw [nxt, if_pos hj, ← bind_taken P new], (look_faked hx).trans a₁⟩
    · simp only [if_neg hj, map_pure, lawWith_pure]
      exact Coupled.pure ⟨P ++ [j], b', by simpa using a₀, rfl, rfl, by rw [nxt, if_neg hj], a₁⟩
  · rintro ⟨v, _, d', _⟩ _ ⟨P, b', a₀, rfl, rfl, rfl, a₁⟩
    obtain rfl : P = List.finRange _ := by simpa using a₀
    obtain ⟨v', a⟩ := law_taken (C := C) (i := i) (z := z) (id := id) (T := p.set) (lines := lines) (List.finRange _) (fun _ => ()) b'
    rw [law_rest h.late h.bad h.honest (h.allows _ (.inl rfl)), closing, toss_form e m, lawWith_seq, forMembers, each_eq_fold _ fun _ => (), a, PMF.pure_bind]
    exact h.tail (.inl rfl) (fun _ => rfl) a₁ (.ses fun _ => trivial)
theorem Begins.ready (h : Begins C k i run Qa Qs log st state (.ready id) o n d) : Claim g C k i run Qa Qs w log st state os (.ready id) z o d b := by
  refine h.quiet rfl ?_
  rw [step_eq]; dsimp only
  by_cases m : ∃ p, (state i).2 id = some p ∧ p.step = 4
  swap; · rw [ready_still fun p e c => m ⟨p, e, c⟩, pure_bind]; exact local_plain (plain_ready (S := S) h.sound)
  obtain ⟨p, e, m⟩ := m
  rw [ready_form e m]
  refine Wp.bind (P := fun r _ => Sound i k r.2 o n) (Local.ses fun u => ?_) fun r _ a => local_plain (plain_ready (S := S) a)
  cases u <;> dsimp only [Option.elim]
  · exact h.sound
  · exact h.sound.turn e (.refl n) rfl (.inl rfl) ((h.sound.round id p e).later (by omega) (by simp [m]) rfl) rfl rfl (by simp [m]) fun _ => rfl
theorem Begins.link {secrets} (h : Begins C k i run Qa Qs log st state (.link id secrets) o n d) :
    Claim g C k i run Qa Qs w log st state os (.link id secrets) z o d b := by
  by_cases m : ∃ p, (state i).2 id = some p ∧ Opens g id p secrets
  swap; · exact h.quiet rfl (by rw [link_still fun p e n => m ⟨p, e, n⟩]; exact trivial)
  obtain ⟨p, e, m⟩ := m
  obtain ⟨q, e', f⟩ := h.shadow.of e
  obtain ⟨f₁, f₂, f₃, f₄, -⟩ := face_eq f
  obtain ⟨y, y₁, -, y₂, -⟩ := h.faces id q e'
  have key : d.key id i = (id, i, p.own.key) := by simp only [Desk.key, y₁, Option.elim_some, y₂, f₃]
  rw [Claim, show beforeStep i (st i) os d (.link id secrets) = pure (.link id secrets, d) from rfl, pure_bind,
    law_rest h.late h.bad h.honest (h.allows _ (.inl rfl)), closing, link_form e m, law_post, law_post, asked, loose, board_tie, key]
  simp only [PMF.bind_map, PMF.bind_bind, PMF.map_bind]
  refine Tied.both _ fun ⟨ok, b'⟩ _ => ?_
  cases ok
  · simp only [Function.comp, Bool.false_eq_true, if_false, PMF.pure_map, PMF.pure_bind, Option.isSome_none]
    exact h.tail (p := pure _) (.inl rfl) (fun _ => rfl) rfl trivial
  have seed (l t) : (track g i S k run (.inr (.link id secrets)) (.links l t) (st i)).2 id =
      some { q with step := 3, seed := (linked g (state i).1.1 i id p secrets).seed, lam := (linked g (state i).1.1 i id p secrets).lam, tie := t } := by
    simp only [track, follow, e', Option.elim_some, eval_bind, move₂, onPool, eval_call, asMoves, eval_pure, Option.map_some, update_self, linked]
    rw [f₁, f₂, f₄, h.sound.key]
  simp only [Function.comp_def, if_true, lawWith_map, ses, lawWith_call, asked, PMF.bind_map, PMF.map_comp, afterLaw, seed, Option.elim_some]
  refine (congrArg (Tied _ _) (PMF.bind_comm ..)).mpr (Tied.both _ fun r hr => ?_)
  obtain ⟨r₁, r₂⟩ := mem_tying y₁ hr
  simp only [r₁, if_true, lawWith_map, lawWith_call, loose, PMF.map_comp]
  exact Tied.maps _ fun u _ => ⟨_, .inl rfl, rfl, rfl, h.faces.keep r₂ nofun, fun _ _ _ => congrFun r₂ _⟩
theorem claimAt_congr {p q : Round Γ} (f : face q = face p) : claimAt g q = claimAt g p := by
  obtain ⟨-, f₂, -, -, f₅, f₆, -, f₈, -⟩ := face_eq f
  unfold claimAt; rw [f₂, f₅, f₆, f₈]
theorem Begins.prove {j m sum path seeds xs} (h : Begins C k i run Qa Qs log st state (.prove id j m sum path seeds xs) o n d) :
    Claim g C k i run Qa Qs w log st state os (.prove id j m sum path seeds xs) z o d b := by
  obtain ⟨x, p, ct, c, a⟩ | ⟨s', e, -⟩ := prove_cases (g := g) (S := S) (run := run) (id := id) h.sound j m sum path seeds xs
  swap; · exact h.quiet rfl (by rw [e]; exact trivial)
  obtain ⟨v, kept, u, stage, pk⟩ := a.stage
  obtain ⟨p', e₁, fit⟩ := h.sound.held id x a.held
  obtain rfl := Option.some_inj.1 (a.round.symm.trans e₁)
  have pl := h.sound.round id p e₁
  have bg := fit.begun j (by simp [stage])
  have two := pl.lines (by rw [fit.tag bg.1]; norm_num)
  obtain ⟨q, e', f⟩ := h.shadow.of e₁
  obtain ⟨-, f₂, f₃, -⟩ := face_eq f
  obtain ⟨y, y₁, y₂, y₃, y₄⟩ := h.faces id q e'
  have hb : y.page (x.order.number j m / y.K) ≠ none := y₄ _ (by
    rw [y₂, f₂, f₃, ← two.1, (two.2 i pl.member).2, ← fit.order]; exact (number_div j a.place).trans_lt bg.2)
  have node (N) : d.node id i N = p.node id i N := by simp only [Desk.node, y₁, Option.elim_some, y₂, y₃, f₂, f₃, Round.node, two.1]
  rw [Claim, show beforeStep i (st i) os d (.prove id j m sum path seeds xs) = pure (.prove id j m sum path seeds xs, d) from rfl, pure_bind,
    law_rest h.late h.bad h.honest (h.allows _ (.inl rfl)), closing, prove_form a pl.early]
  simp only [lawWith_map, law_post', loose, asked]
  rw [board_prove, show d.node (p.node id i (x.order.number j m)).1 i (claimAt g p _).n = _ from node _]
  simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, show (p.node id i (x.order.number j m)).1 = id from rfl]
  refine Tied.both _ fun ⟨τ, b'⟩ _ => ?_
  cases τ with
  | none =>
    simp only [Function.comp, Option.elim_none, PMF.pure_map, afterLaw]
    exact Coupled.pure ⟨_, .inl rfl, rfl, rfl, h.faces.keep rfl nofun, fun _ _ _ => rfl⟩
  | some τ =>
    have l (ℓ) : ((track g i S k run (.inr (.prove id j m sum path seeds xs)) (.proved ℓ τ) (st i)).1.2.1.pools id).map (fun h : Held Γ => h.stage j) =
        some (.proved ct m c xs ℓ) := by
      have : ledgerAt g i S k run (.inr (.prove id j m sum path seeds xs)) (.proved ℓ τ) (st i) = (state i).1.2.1.staged id x j (.proved ct m c xs ℓ) := by
        rw [h.shadow.ledgerAt, ← h.sound.key, a.code.2]; rfl
      simp only [track, In₂.inner, Option.elim_some, this, Ledger.staged, update_self, Option.map_some]
    have r (ℓ) : (track g i S k run (.inr (.prove id j m sum path seeds xs)) (.proved ℓ τ) (st i)).2 id = some q := e'
    simp only [Function.comp, Option.elim_some, afterLaw, l, r, claimAt_congr f, f₂, ← fit.order, PMF.map_comp]
    refine Tied.maps _ fun r hr => ?_
    obtain ⟨r₁, r₂⟩ := mem_opening y₁ hb hr
    obtain ⟨π, r₁⟩ := Option.isSome_iff_exists.1 r₁
    simp only [Function.comp, r₁, Option.map_some, Option.elim_some]
    exact ⟨_, .inl rfl, rfl, rfl, h.faces.keep r₂ nofun, fun _ _ _ => by rw [r₂]⟩

end Glaze.Game.Joined.Arguing
