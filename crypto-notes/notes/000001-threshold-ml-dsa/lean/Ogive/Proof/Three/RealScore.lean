import Ogive.Proof.Three.RealLists
/-! # Score on both sides -/
noncomputable section
namespace Ogive.Three.Proof.RealStep
open Classical Finset Common Common.Hop Three.Front
open Function hiding eval
variable {Γ : Setting} {α : Type} {g : Table Γ} {a : Rho × Mat} {x₀ : Option Pair} {β β' : Books Γ} {e e' : Extra Γ} {σ : State Γ} {i : Γ.Party} {d₁ : Hash}

/-! ## Values at points, with types that do not read the point -/
section
variable (G : Ogive.Table .three Γ) (d : Hash)
def hClaim (c : Told Γ) (n : ℕ) (w : Word) : Hash := G (pt (.claim d c.1 n w c.2))
def hStage (n kit : ℕ) (l : List Bytes) : Hash := G (pt (.stage d n kit l))
def hAsked (r : Request Γ) : Hash := G (pt (.asked d r))
def hCall (n : ℕ) : Hash := G (pt (.call d n))
def hMask (i : Γ.Party) (k : Key) : Resp := G (pt (.mask d i k))
theorem ev_claim (o n w pc) : eval (α := no_index Hash) G (H (.claim d o n w pc)) = hClaim G d (o, pc) n w := rfl
theorem ev_stage (n kit l) : eval (α := no_index Hash) G (H (.stage d n kit l)) = hStage G d n kit l := rfl
theorem ev_asked (r) : eval (α := no_index Hash) G (H (.asked d r)) = hAsked G d r := rfl
theorem ev_call (n) : eval (α := no_index Hash) G (H (.call d n)) = hCall G d n := rfl
theorem ev_mask (i k) : eval (α := no_index Resp) G (H (.mask d i k)) = hMask G d i k := rfl
def masksOf (pid : Hash) (S : Seats Γ) (p : Fin 3) : Fin 3 → Masks Γ := eval G (own p fun c => stream pid S c (.stage d))
theorem ev_masks (pid : Hash) (S : Seats Γ) (p : Fin 3) :
    eval (α := no_index (Fin 3 → Masks Γ)) G (own (α := no_index (Masks Γ)) p fun c => stream pid S c (.stage d)) = masksOf G d pid S p := rfl
end
theorem blind_masks : masksOf (seen0 g) = masksOf (ora g) := by funext d pid S p; simp only [masksOf, eval_own, blind_stream]
theorem blind_points : hClaim (seen0 g) = hClaim (ora g) ∧ hStage (seen0 g) = hStage (ora g) ∧ hAsked (seen0 g) = hAsked (ora g) ∧ hCall (seen0 g) = hCall (ora g) :=
  ⟨rfl, rfl, rfl, rfl⟩
/-- The digest of a Claim. -/
def claimOf (G : Ogive.Table .three Γ) (P : Pool Γ) (pid d : Hash) (st : Stage Γ) (told : Counts Γ) (c : Word) (n : ℕ) : Hash :=
  hClaim G d (eval G (toldOf P pid st told c n)) n c
theorem eval_claim (G : Ogive.Table .three Γ) (P : Pool Γ) (pid d st told c n) : eval G (claim pid P d st told c n).run =
    if told = below st.places.length told then some (claimOf G P pid d st told c n) else none := by
  simp only [claim, eval_optionBind, eval_test, eval_up, ev_claim, claimOf, toldOf, eval_bind, eval_pure, Option.bind_some]
  split_ifs <;> rfl
theorem blind_told (P : Pool Γ) (pid st told c n) : eval (seen0 g) (toldOf P pid st told c n) = eval (ora g) (toldOf P pid st told c n) :=
  blind_only g (only_toldOf fun _ => ⟨trivial, fun _ => ⟨trivial, trivial⟩⟩)
theorem picks_congr {Y Y' : Type} (l : Listed Y) (m : Y') (A t coin s n) :
    picks (f := .three) (Γ := Γ) A t d₁ (⟨l.pid, l.mu, l.places, m⟩ : Listed Y') coin s n = picks A t d₁ l coin s n := rfl
section
variable (g a x₀ d₁) (r : Γ.Party → Pair) (t : Vec 6 Fq) (L : Listed (Ask .three Γ)) (Q : Pool Γ) (rq : Request Γ) (coin : Fin 3 → Key) (d₂ d₀ : Hash) (done : ℕ)
/-- The stage, its digest and its tables. -/
def stageOf : Stage Γ := let places := eval (ora g) (picks a.2 t d₁ L coin done rq.sizes.1)
  ⟨places, rq.sizes.2, eval (ora g) (own Q.p (realO a.2 Q L.pid r x₀ rq.sizes.2 places))⟩
def digestOf (st : Stage Γ) : Hash := hStage (ora g) d₀ rq.sizes.1 rq.sizes.2 (st.places.map (·.2.2.ctilde))
def tablesOf (st : Stage Γ) (d : Hash) : Tables Γ :=
  tables st.places.length Q.p st.o (eval (ora g) (pieces L.pid Q st)) (masksOf (ora g) d L.pid Q.S Q.p)
def replyOf (st : Stage Γ) (d : Hash) : Counts Γ × Counts Γ × Tables Γ :=
  (st.o Q.p + eval (ora g) (veils L.pid Q d₂ st.places st.kit Q.p), eval (ora g) (veils L.pid Q d₂ st.places st.kit (Q.p + 2)), tablesOf g L Q st d)
end
theorem ev_score {r t L Q rq coin d₂ d₀ done pb} (fine : e.Fine) (hk : β.key = some (r, t)) (hat : β.at i d₁ = some (L, Q))
    (bg : eval (seen0 g) (begin d₁ (β.stages (i, d₁)).getLast? rq) = (coin, d₂, done, pb))
    (start : (∃ n kit c, rq = .first n kit c ∧ d₀ = d₂) ∨ ∃ n kit told y z, rq = .later n kit told ∧ (β.stages (i, d₁)).getLast? = some y ∧
      (e.digs (i, d₁)).getLast? = some z ∧ d₀ = claimOf (ora g) Q L.pid z.d y.st told 0 y.st.places.length) :
    let V := vaultOn a x₀ g (.score i d₁ rq) (β, e); let st := stageOf g a x₀ d₁ r t L Q rq coin done; let d := digestOf g rq d₀ st
    V = (([], 0), β, { e with odd := True }) ∨ ∃ z e', z.d = d ∧ e'.Fine ∧ e'.lbs = e.lbs ∧ e'.digs = update e.digs (i, d₁) (e.digs (i, d₁) ++ [z]) ∧
      V = ((st.places.map (·.1), replyOf g L Q d₂ st d), { β with stages := update β.stages (i, d₁) (β.stages (i, d₁) ++
        [⟨rq, hAsked (ora g) pb rq, d₂, coin, done + rq.sizes.1, st, tablesOf g L Q st d⟩]) }, e') := by
  have own' {β : Type} [Zero β] (p) (x : Fin 3 → Three.Code Γ β) (h : ∀ c, eval (seen0 g) (x c) = eval (ora g) (x c)) :
      eval (seen0 g) (own p x) = eval (ora g) (own p x) := by simp only [eval_own, h]
  simp only [vault_fine _ _ _ _ _ _ fine, step, hk, hat, score, eval_bind, eval_run, bg, eval_open', ev_asked, ev_stage, blind_points, show v₀.named = false from rfl,
    Bool.false_eq_true, if_false, scoreByDigest, show v₀.tables = false from rfl]
  obtain ⟨told, hs⟩ : ∃ told, eval (plainAns g) (match rq, (β.stages (i, d₁)).getLast?, (e.digs (i, d₁)).getLast? with
      | .later _ _ told, some y, some z => run do
        let c ← toldOf Q L.pid y.st told 0 y.st.places.length; pure (some c, ← H (.claim z.d c.1 y.st.places.length 0 c.2))
      | _, _, _ => pure (none, d₂) : C Γ (Option (Told Γ) × Hash)) = (told, d₀) := by
    rcases start with ⟨n, kit, c, rfl, rfl⟩ | ⟨n, kit, told, y, z, rfl, hy, hz, rfl⟩
    · exact ⟨none, rfl⟩
    · simp only [hy, hz, eval_run, eval_bind, eval_pure, ev_claim, blind_points, blind_told]; exact ⟨_, rfl⟩
  erw [hs]
  rw [ev_if]
  split_ifs
  · simp only [eval_bind, eval_run, eval_pure, Option.elim_some, blind_veils, blind_pieces, own' _ _ fun c => blind_realO .., ev_masks, blind_masks, eval_open', ev_stage, blind_points]
    simp only [stageOf, digestOf, tablesOf, replyOf]
    generalize eval (ora g) (picks a.2 t d₁ L coin done rq.sizes.1) = pl
    refine .inr ⟨⟨coin, told, rq.sizes.1, rq.sizes.2, pl, hStage (ora g) d₀ rq.sizes.1 rq.sizes.2 (pl.map (·.2.2.ctilde))⟩, _, rfl, ?_, ?_, ?_, rfl⟩
    exacts [⟨fine.1, fine.2⟩, rfl, rfl]
  · exact .inl rfl
theorem on_odd (p : Clerk.Code Γ α) (t : Books Γ × Extra Γ) (h : t.2.odd) : (onHost (vaultOn a x₀ g) p t).2.2.odd := by
  induction p generalizing t with
  | ret => exact h
  | draw _ _ ih => exact ih _ t h
  | ask x k ih => exact ih _ _ (by rw [show t = (t.1, t.2) from rfl, vault_odd _ _ _ _ _ _ h]; exact h)
theorem ev_coin {L Q c} (fine : e.Fine) (hat : β.at i d₁ = some (L, Q)) : let V := vaultOn a x₀ g (.coin i d₁ c) (β, e)
    V = (false, β, { e with odd := True }) ∨ ∃ e' b, Calmly e e' ∧ (b = true ↔ update c (Q.p + 1) 0 = eval (ora g) (own Q.p (halves L.pid Q.S d₁))) ∧ V = (b, β, e') := by
  have blind : eval (seen0 g) (own Q.p (halves L.pid Q.S d₁)) = eval (ora g) (own Q.p (halves L.pid Q.S d₁)) := by simp only [eval_own, blind_halves]
  simp only [vault_fine _ _ _ _ _ _ fine, step, hat, Option.elim_some, coin]
  by_cases m : update c (Q.p + 1) 0 = eval (ora g) (own Q.p (halves L.pid Q.S d₁)) <;> by_cases o : (β.live d₁).isSome <;>
    simp only [o, if_true, if_false, eval_map, eval_run, blind, m, eval_bind, eval_sec, plainAns, decide_true, decide_false, Bool.false_eq_true, eval_pure]
  · refine .inr ⟨_, true, ?_, by simp, rfl⟩; exact ⟨⟨fine.1, fine.2⟩, rfl, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨e, false, ⟨fine, rfl, rfl⟩, by simp, rfl⟩
  · exact .inr ⟨e, false, ⟨fine, rfl, rfl⟩, by simp, rfl⟩
theorem Rel.calm (h : Rel g a x₀ β e σ) (c : Calmly e e') : Rel g a x₀ β e' σ :=
  ⟨c.1, h.key, h.making, h.keyed, h.log, h.same, h.seated, c.2.2 ▸ h.empty,
    fun j => (h.kept j).agree rfl rfl rfl fun _ => ⟨rfl, rfl, rfl, by rw [c.2.1], by rw [c.2.2]⟩⟩
/-- The rest of Score, after its start. -/
theorem fits_scored (h : Rel g a x₀ β e σ) {r l P rq coin d₂ d₀ done J m} (hk : β.key = some (r, vector a.2 (allOf r x₀))) (hl : (σ.keepers i).lists d₁ = some l)
    (hP : (σ.keepers i).pools l.pid = some P) (hat : β.at i d₁ = some (⟨l.pid, l.mu, l.places, m⟩, bare P J)) (open' : e.lbs (i, d₁) = none ∧ β.sealed (i, d₁) = none)
    (bg : eval (seen0 g) (begin d₁ (β.stages (i, d₁)).getLast? rq) = (coin, d₂, done, l.more.pb))
    (start : (∃ n kit c, rq = .first n kit c ∧ d₀ = d₂) ∨ ∃ n kit told y z, rq = .later n kit told ∧ (β.stages (i, d₁)).getLast? = some y ∧
      (e.digs (i, d₁)).getLast? = some z ∧ d₀ = claimOf (ora g) P l.pid z.d y.st told 0 y.st.places.length) :
    let st := stageOf g a x₀ d₁ r (vector a.2 (allOf r x₀)) ⟨l.pid, l.mu, l.places, m⟩ P rq coin done; let d := digestOf g rq d₀ st
    let V := vaultOn a x₀ g (.score i d₁ rq) (β, e)
    Fits g a x₀ σ i (some (replyOf g ⟨l.pid, l.mu, l.places, m⟩ P d₂ st d), ((σ.keepers i).setPool l.pid { P with more.next := rq.sizes.2 + st.places.length }).setList d₁
        (some { l with more := ⟨hAsked (ora g) l.more.pb rq, .scored coin d₂ d (done + rq.sizes.1) st⟩ }))
      ((some V.1.2, ((strip (σ.keepers i)).setPool l.pid { P with more.next := rq.sizes.2 + V.1.1.length }).setList d₁
        (some { stripL l with more := .scored (done + rq.sizes.1) V.1.1 })), V.2) := by
  intro st d V
  rcases ev_score (g := g) (a := a) (x₀ := x₀) h.fine hk hat bg start with ev | ⟨z, e', zd, fine, lbs, digs, ev⟩ <;> simp only [V, ev]
  · exact .inl trivial
  have ag (y) (c : y ≠ (i, d₁)) (v) : Agree β { β with stages := update β.stages (i, d₁) v } e e' y :=
    ⟨rfl, upd_ne c .., rfl, by rw [digs, upd_ne c], by rw [lbs]⟩
  have k₁ := (h.kept i).setPool (P' := { P with more.next := rq.sizes.2 + st.places.length }) hP ⟨rfl, rfl, rfl, rfl⟩
  refine .inr ⟨rfl, ?_, h.update fine rfl rfl rfl (lbs ▸ h.empty) (fun j c => (h.kept j).agree rfl rfl rfl fun _ => ag _ (fun x => c (congrArg Prod.fst x)) _)
    (k₁.setList rfl rfl rfl (fun _ c => ag _ (fun x => c (congrArg Prod.snd x)) _) ⟨((h.kept i).lists _ _ hl).1, ?_⟩)⟩
  · rw [strip_setList, strip_setPool, List.length_map]; rfl
  · refine ⟨⟨_, by dsimp only; rw [upd_self, List.getLast?_concat], rfl, rfl, rfl, rfl, rfl⟩, ⟨z, by rw [digs, upd_self, List.getLast?_concat], zd⟩, by rw [lbs]; exact open'.1, open'.2⟩
theorem fits_score (h : Rel g a x₀ β e σ) (i d₁ rq) {s} (hs : σ.key = some s) : Fits g a x₀ σ i (eval (ora g) (Three.score a.2 (vector a.2 s) s (σ.keepers i) d₁ rq))
    (onHost (vaultOn a x₀ g) (Clerk.score i (strip (σ.keepers i)) d₁ rq) (β, e)) := by
  have kept := h.kept i
  have no (e') (c : Calmly e e') : Fits (α := Option (Counts Γ × Counts Γ × Tables Γ)) g a x₀ σ i (none, (σ.keepers i).setList d₁ none)
      ((none, (strip (σ.keepers i)).setList d₁ none), β, e') := .inr ⟨rfl, (strip_setList _ d₁ none).symm, (h.calm c).quiet (((h.calm c).kept i).setList_none _)⟩
  have no₀ := no e ⟨h.fine, rfl, rfl⟩
  simp only [Three.score, Clerk.score, eval_orElse, eval_optionBind, eval_need, eval_test, eval_up, on_orElse, on_optionBind, on_need, on_test, on_lift, on_ask, on_optionPure,
    show (strip (σ.keepers i)).lists d₁ = ((σ.keepers i).lists d₁).map stripL from rfl, show (strip (σ.keepers i)).pools = (σ.keepers i).pools from rfl]
  cases hl : (σ.keepers i).lists d₁ with
  | none => exact no₀
  | some l =>
  simp only [Option.map_some, Option.elim_some, Option.bind_some, show (stripL l).pid = l.pid from rfl, show (stripL l).places = l.places from rfl,
    show (stripL l).more = turn l.more.phase from rfl]
  cases hP : (σ.keepers i).pools l.pid with
  | none => exact no₀
  | some P =>
  obtain ⟨r, hk, hs'⟩ := h.has_key hP
  cases hs.symm.trans hs'
  obtain ⟨-, J, seat⟩ := kept.pools _ P hP
  obtain ⟨⟨m, x⟩, st⟩ := kept.lists _ l hl
  have hat : β.at i d₁ = some (⟨l.pid, l.mu, l.places, m⟩, bare P J) := by obtain ⟨Q, y, z⟩ := h.at x; cases seat.symm.trans y; exact z
  simp only [Option.elim_some, Option.bind_some]
  cases rq with
  | release => cases l.more.phase <;> exact no₀
  | first n kit c =>
    cases ph : l.more.phase with
    | scored | released => simp only [enter, ph]; exact no₀
    | listed =>
    rw [ph] at st
    simp only [enter, ph, turn, eval_optionBind, eval_test, eval_up, eval_H, eval_optionPure, on_optionBind, on_lift, on_ask, on_test, on_optionPure, Option.elim_some,
      Option.bind_some]
    rcases ev_coin (g := g) (a := a) (x₀ := x₀) (c := c) h.fine hat with ev | ⟨e', b, calm, hb, ev⟩ <;> rw [ev]
    · simp only [Bool.false_eq_true, if_false, Option.elim_none]; exact .inl trivial
    by_cases t : update c (P.p + 1) 0 = eval (ora g) (own P.p (halves l.pid P.S d₁))
    swap
    · simp only [if_neg t, if_neg (mt hb.1 t)]; exact no e' calm
    simp only [if_pos t, if_pos (hb.2 t), Option.elim_some, Option.bind_some]
    by_cases t : 1 ≤ n ∧ 0 + n ≤ l.places.length ∧ P.more.next ≤ kit ∧ kit + n ≤ P.more.count
    swap
    · simp only [if_neg t]; rw [if_neg (by exact t)]; exact no e' calm
    simp only [if_pos t]; rw [if_pos (by exact t)]
    simp only [Option.elim_some, Option.bind_some, eval_bind, eval_pure, ev_asked, ev_stage, ev_masks]
    exact fits_scored (h.calm calm) (rq := .first n kit c) hk hl hP hat ⟨calm.2.2 ▸ st.2.1, st.2.2⟩ (by rw [st.1]; rfl) (.inl ⟨_, _, _, rfl, rfl⟩)
  | later n kit told =>
    cases ph : l.more.phase with
    | listed | released => simp only [enter, ph]; exact no₀
    | scored coin d₂ d done sg =>
    rw [ph] at st
    obtain ⟨⟨y, hy, e₁, rfl, rfl, rfl, rfl⟩, ⟨z, hz, rfl⟩, op⟩ := st
    simp only [enter, ph, turn, eval_optionBind, eval_claim, eval_optionPure, on_optionBind, on_test, on_optionPure, List.length_map]
    by_cases t : told = below y.st.places.length told
    swap
    · simp only [if_neg t]; exact no₀
    simp only [if_pos t, Option.elim_some, Option.bind_some]
    by_cases t : 1 ≤ n ∧ y.done + n ≤ l.places.length ∧ P.more.next ≤ kit ∧ kit + n ≤ P.more.count
    swap
    · simp only [if_neg t]; rw [if_neg (by exact t)]; exact no₀
    simp only [if_pos t]; rw [if_pos (by exact t)]
    simp only [Option.elim_some, Option.bind_some, eval_bind, eval_pure, ev_asked, ev_stage, ev_masks]
    exact fits_scored h (rq := .later n kit told) hk hl hP hat op (by rw [hy, ← e₁]; rfl) (.inr ⟨_, _, _, y, z, rfl, hy, hz, rfl⟩)
end Ogive.Three.Proof.RealStep
