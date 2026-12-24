import MoulinMajority.Adaptive.Counted.Proof.AnswerRun
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.AnswerChunk
/-! # The answers to queries on bytes -/
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.OnBytes.Code.Query
open Classical Shared.Games Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open MoulinMajority.Adaptive.OnBytes.Counted (Chunk)
open MoulinMajority.Counted (Prices)
open MoulinMajority.Counted.Forgery (Tolls rowAt)
open MoulinMajority.Counted.Forgery.Ans (byLength tieK tieP tieP_iff rowAt_some)
open MoulinMajority.Counted.Answer (answerBy plays_h plays_a kept_low row0 row1)
open MoulinMajority.Counted.Programs.Ans (run_above has_bytes rest)
variable {Q' Z α : Type} {V : Z → Type} [Data Q'] {R' : Q' → Type} [∀ x, Data (R' x)] {E : Library} {v : Val} {c c' c'' : Code} {b k k' k'' : ℕ}

theorem tie_ev (w y : Bytes) : Ev E (pair (code w) (code y)) (rowAt w y ≠ none) (sized 2) tieK (7600 + (code w).size + 5 * (code y).size) := by
  have := has_bytes w; have := has_bytes y
  refine Ev.test (a := 2) ?_ (tieP_iff w y)
  exact Ev.le (v := pair (num (Cost.pack w)) (num (Cost.pack y))) (by unfold tieP; infer_instance) (by simp +ground only [wd_eq]; omega)
theorem ex_if {Q : Type} {R : Q → Type} {J : Port Q R} {P : Prop} {p : Prog Q R α} {r : Rep α} (h : Ev E v P (sized b) c k) (h' : P → Ex E 0 J v p r c' k')
    (h'' : ¬ P → Ex E 0 J v p r c'' k'') : Ex E 0 J v p r (.ite c c' c'') (k + max k' k'' + 1) :=
  ⟨Sim.test h (fun _ _ q => (h' q).out.mono fun _ _ _ a => ⟨a.1, by have := a.2; simp only; omega⟩)
    fun _ _ q => (h'' q).out.mono fun _ _ _ a => ⟨a.1, by have := a.2; simp only; omega⟩⟩
/-- From the state, a call of G or the PRF and the number of a chunk. -/
theorem aimed_made : Made 18000 fun a => ∀ (Q' Z : Type) (V : Z → Type) [Data Q'] (R' : Q' → Type) [∀ x, Data (R' x)] E g [Flips E] [Tolls E g] ρ e
    (d : (z : Z) → Val → V z) cell G (s : HiddenStore G) m u (f : Fun) (i : Fin (2 ^ 14)) ℓ, Celled (R' := R') e d cell → Viewed s m u → (code f).size ≤ ℓ →
    Ex E 0 (Port.low E R' ρ e d) (pair u (pair (code f) (code i))) (piece s m cell (Stored.target s f) i) (sized 16386) a
      (26 * ℓ + 863000 + (17 * g + byLength g ℓ)) := by
  apply Exists.intro; refine ⟨fun Q' Z V _ R' _ E g _ _ ρ e d cell G s m u f i ℓ H h l => ?_, ?_⟩
  · have T := evAfter (v := pair u (pair (code f) (code i))) (c' := .pair .fst (.comp .fst .snd)) (target_made.spec E G s m u f ℓ h l) rfl
    have I : Ev E (pair u (pair (code f) (code i))) i (fun i t => t = code i) (.comp .snd .snd) 3 := ⟨_, _, rfl, rfl, le_rfl⟩
    have a : (code (Stored.target s f)).size ≤ ℓ + 320 := let ⟨_, _, _, a, _⟩ := T.out; a.1 ▸ a.2
    refine (Ex.from (c' := piece_made.code) (n' := 2 * ℓ + 84300 + (17 * g + byLength g ℓ) + 2 * (code (Stored.target s f)).size + 712300)
      ((T.two I).two ((var_place 4 h.2.2.2.2).out E)) ?_).mono (fun _ _ => id) (by omega)
    rintro _ ⟨_, t, rfl, ⟨_, _, rfl, ⟨rfl, -⟩, rfl⟩, q⟩
    exact piece_made.spec _ _ E _ cell G s m _ i t _ (ex_cell H ℓ _ i (a.trans (by omega))) q
  · exact Sized.out.trans (by decide +kernel)
/-- The first chunk at the label of the tie weights starts with a row of the table below. -/
theorem tied_made : Made 2000 fun a => ∀ (Q' Z : Type) (V : Z → Type) [Data Q'] (R' : Q' → Type) [∀ x, Data (R' x)] E g [Flips E] [Tolls E g] ρ e
    (d : (z : Z) → Val → V z) ora w y (i : Fin (2 ^ 14)) (u : Chunk) t ℓ, Adaptive.Code.Holding (R' := R') e d ora → (code w).size + (code y).size + 4 ≤ ℓ →
    sized 16386 u t → Ex E 0 (Port.low E R' ρ e d) (pair (pair (code w) (code y)) (pair (code i) t)) (((rowAt w y).filter fun _ => i = 0).elim (pure u) fun x =>
      (fun v j => if h : j.val < 1280 then v ⟨j, h⟩ else u j) <$> ora (.tie x.1 x.2.1 x.2.2)) (sized 16386) a (7 * ℓ + 261200 + (11 * g + byLength g ℓ)) := by
  apply Exists.intro; refine ⟨fun Q' Z V _ R' _ E g _ _ ρ e d ora w y i u t ℓ H l h => ?_, ?_⟩
  · have : Var (pair (pair (code w) (code y)) (pair (code i) t)) i (sized 15) (.comp .fst .snd) 3 := var_at (fun _ => rfl) ⟨rfl, size_lt.2 i.isLt⟩
    have := evAfter (v := pair (pair (code w) (code y)) (pair (code i) t)) (c' := .fst) (tie_ev (E := E) w y) rfl
    refine (ex_if (P := i.val = 0 ∧ rowAt w y ≠ none) inferInstance (c' := .comp (.comp laid_made.code (.pair .snd (.comp .snd (.comp .snd .fst))))
      (.pair .id (.comp fetch (.pair (.pair (.num 2) (.pair (.num 0) .fst)) (.num 10240))))) (k' := 2 * ℓ + 253500 + (11 * g + byLength g ℓ))
      (c'' := .comp .snd .snd) (k'' := 3) (fun q => ?_) fun q => ?_).mono (fun _ _ => id) (by simp +ground only []; omega)
    · obtain ⟨x, r⟩ := Option.ne_none_iff_exists'.1 q.2
      obtain ⟨o, f, he, hf, ho⟩ := H (.tie x.1 x.2.1 x.2.2)
      rw [r, Option.filter_some, if_pos (decide_eq_true (Fin.ext q.1)), Option.elim_some, ho, show (fun (v : Fin 1280 → Fin 256) (j : Fin 2048) =>
        if h : j.val < 1280 then v ⟨j, h⟩ else u j) = fun v => laid (List.ofFn v) u from funext₂ fun v j => by
          rw [laid, List.getD_eq_getElem?_getD, List.getElem?_ofFn]; split_ifs <;> rfl]
      refine (Ex.map (f := fun v => laid (List.ofFn v) u) (s := fun _ => sized 16386) (h := (ex_fetch (n := 1280) (he.trans (rowAt_some r)) hf ℓ ?_).after rfl) (h' := fun v =>
        ev_both ((ev_snd v.ok).as fun _ => sized_le (α := Bytes) (b := 16386) (by decide)) ⟨_, _, rfl, h, le_rfl⟩ (laid_made.spec E _ u))).mono (fun _ _ => id) ?_
      · simp +ground only [Val.size]; omega
      · simp +ground only []; omega
    · rw [(Option.filter_eq_none_iff (o := rowAt w y)).2 fun x r e => ?_]
      swap; · exact q ⟨congrArg Fin.val (of_decide_eq_true e), r ▸ Option.some_ne_none x⟩
      exact Ex.pure (h := ⟨_, _, rfl, h, le_rfl⟩)
  · exact Sized.out.trans (by decide +kernel)

/-! ## The five kinds -/
abbrev hashCode : Code := .comp fetch (.pair (.pair (.num 20) (.pair (.pair (.num 0) (.pair (.num 0) rest)) (.num 0))) (.num 512))
abbrev genCode : Code := .comp (.comp tied_made.code (.pair (.comp (.pair .fst (.comp .fst .snd)) (.comp rest .fst))
  (.pair (.comp .snd (.comp .snd (.comp rest .fst))) .snd))) (.pair .id (.comp aimed_made.code (.pair (.comp .fst .snd)
    (.comp (.pair (.pair (.num 1) (.pair .fst (.comp .fst .snd))) (.comp .snd .snd)) rest))))
abbrev prfCode : Code := .comp aimed_made.code (.pair (.comp .fst .snd) (.comp (.pair (.pair (.num 2) (.pair .fst
  (.pair (.comp .fst .snd) (.comp .fst (.comp .snd .snd))))) (.comp .snd (.comp .snd .snd))) rest))
/-- The answer to a query, where c answers for H and ExpandA. -/
abbrev answering (c : Code) : Code := Cost.pick (MoulinMajority.Counted.Programs.Ans.above 10) [c, hashCode, genCode, prfCode] 0
theorem size_answering (h : c.size ≤ 2 ^ 14) : (answering c).size ≤ 2 ^ 16 := have : Sized _ _ := ⟨h⟩; Sized.out.trans (by decide +kernel)
variable {G : Setup} {π : Prices} [Flips E] [Tolls E π.g] {ρ : ℕ} {e : Z → ℕ × Val} {d : (z : Z) → Val → V z} {s : HiddenStore G} {m : Memo}
  {hash : Bytes → Prog (Q' ⊕ Z) (Two R' V) Out}
open MoulinMajority.Counted.Forgery in
/-- Queries of the hash, G and the PRF read the first part of the state alone. -/
theorem celled {ora cell rho A set nums u t} (H : Adaptive.Code.Holding e d ora) (H' : Celled e d cell) (h : Viewed s m u) (r₂ : Ans.Row nums 2 [4900, 3, 2])
    (r₃ : Ans.Row nums 3 [1124500, 34, 28]) (r₄ : Ans.Row nums 4 [863300, 27, 17]) (z : Counted.Call G) (hz : z.isOra) (hk : 2 ≤ z.kind) :
    Sim 0 (Port.low E R' ρ e d) (fun r (w : Val × ℕ) g => sized (2 ^ 18) r w.1 ∧ w.2 + (code z).size + g ≤ MoulinMajority.Counted.Forgery.steps π nums z.kind (code z).size)
      (ansOf hash ora cell s m rho A set z) (run E (answering c) (pair (code z) (pair u t))) := by
  obtain ⟨ℓ, l⟩ : ∃ ℓ, (code z).size = ℓ := ⟨_, rfl⟩
  rw [l]
  cases z with
  | hash x =>
    obtain ⟨o, f, he, hf, ho⟩ := H' (.pub (.hash x), .short)
    change (pair (num 11) (code x)).size = ℓ at l
    refine Sim.picked (c := hashCode) (run_above (i := 11) (d := 1)) rfl (Eq.mpr (congrArg (Sim _ _ _ · _) ho) ((ex_fetch (n := 64) he hf ℓ ?_).after rfl).out)
      fun _ _ _ _ a b => ⟨sized_le (by norm_num) b.1, ?_⟩
    · change (pair (num 20) (pair (pair (num 0) (pair (num 0) (code x))) (num 0))).size + _ + 2 ≤ _
      simp +ground only [Val.size] at l ⊢; omega
    · exact le_of_le_of_eq (by have := b.2; simp +ground only [] at this a ⊢; omega) (r₂.steps' ℓ).symm
  | g w y i =>
    change (pair (num 12) (pair (code w) (pair (code y) (code i)))).size = ℓ at l
    have l' : (code w).size + (code y).size + 4 ≤ ℓ := by simp +ground only [Val.size] at l; omega
    have X : Ex E 0 (Port.low E R' ρ e d) (pair (code (Counted.Call.g (G := G) w y i)) (pair u t)) (ansOf hash ora cell s m rho A set (.g w y i))
        (sized (α := Chunk) 16386) genCode _ :=
      Ex.bind (f := fun _ => sized 16386) (h := (aimed_made.spec Q' Z V R' E π.g ρ e d cell G s m u (.g w y) i ℓ H' h (size_g.trans_le l')).after rfl)
        (h' := fun z => (tied_made.spec Q' Z V R' E π.g ρ e d ora w y i z.a z.w ℓ H l' z.ok).after rfl)
    refine Sim.picked (run_above (i := 12) (d := 2)) rfl X.out fun _ _ _ _ a b => ⟨sized_le (by norm_num) b.1, ?_⟩
    exact le_of_le_of_eq (by have := b.2; simp +ground only [] at this a ⊢; omega) (r₃.steps' ℓ).symm
  | prf key w y i =>
    change (pair (num 13) (pair (code key) (pair (code w) (pair (code y) (code i))))).size = ℓ at l
    refine Sim.picked (c := prfCode) (run_above (i := 13) (d := 3)) rfl ((aimed_made.spec Q' Z V R' E π.g ρ e d cell G s m u (.prf key w y) i ℓ H' h
      (size_prf.trans_le (by simp +ground only [Val.size] at l; omega))).after rfl).out fun _ _ _ _ a b => ⟨sized_le (by norm_num) b.1, ?_⟩
    exact le_of_le_of_eq (by have := b.2; simp +ground only [] at this a ⊢; omega) (r₄.steps' ℓ).symm
  | h | a => exact absurd hk (Nat.not_le.2 (by simp [Counted.Call.kind]))
  | _ => cases hz
/-- The steps of the five kinds of queries, from place 48 on. -/
def _root_.MoulinMajority.Adaptive.OnBytes.Code.nums : ℕ → ℕ :=
  MoulinMajority.Counted.Forgery.rowsAt [[10440, 7, 2], [193400, 0, 300], [4900, 3, 2], [1124500, 34, 28], [863300, 27, 17]]
open MoulinMajority.Counted.Forgery in
theorem answers {ora cell rho A set} (mat : ∀ u, E.law 2 u = (unif Mat).map code ∧ E.fee 2 u ≤ 7680 * 25) (H : Adaptive.Code.Holding e d ora)
    (H' : Celled e d cell) (h : Reads s m rho A set v) (below : ∀ x, Ex E 0 (Port.low E R' ρ e d) (pair (code x) (num 0)) (hash x) (sized (2 ^ 18)) c
      ((code x).size + 6 + π.g * ((code x).size / 1088 + 2))) : Answers E π nums ρ e d (ansOf hash ora cell s m rho A set) (answering (answerBy c)) v := by
  obtain ⟨_, t, u, h, h', rfl⟩ := h
  have r : Ans.Row nums 0 [10440, 7, 2] ∧ Ans.Row nums 1 [193400, 0, 300] ∧ Ans.Row nums 2 [4900, 3, 2] ∧ Ans.Row nums 3 [1124500, 34, 28] ∧
    Ans.Row nums 4 [863300, 27, 17] := by unfold Ans.Row; decide
  intro z hz
  cases z with
  | h x =>
    refine Sim.picked (run_above (i := 9) (d := 0)) rfl (plays_h (t := pair _ (pair _ (pair _ t.snd))) h.2 x (below x)) fun _ _ _ _ a b => ⟨b.1, ?_⟩
    have := b.2; rw [row0.steps'] at this
    exact le_of_le_of_eq (show _ + (pair (num 9) (code x)).size + _ ≤ _ by simp only [Nat.size_zero] at a ⊢; omega) (r.1.steps' (pair (num 9) (code x)).size).symm
  | a x =>
    refine Sim.picked (run_above (i := 10) (d := 0)) rfl (plays_a (kept_low H) rfl mat x) fun _ _ _ _ a b => ⟨b.1, ?_⟩
    have := b.2; rw [row1.steps'] at this
    exact le_of_le_of_eq (show _ + (pair (num 10) (code x)).size + _ ≤ _ by simp only [Nat.size_zero] at a ⊢; omega)
      (r.2.1.steps' (pair (num 10) (code x)).size).symm
  | _ => exact celled H H' h' r.2.2.1 r.2.2.2.1 r.2.2.2.2 _ hz (by simp [Counted.Call.kind])
theorem _root_.MoulinMajority.Adaptive.OnBytes.Code.queries : Answered nums := by
  refine ⟨⟨answering (answerBy (.comp .ask (.comp .id .fst))), size_answering (by decide +kernel), ?_⟩,
    answering (answerBy (.comp .ask (.pair (.num 0) .fst))), size_answering (by decide +kernel), ?_⟩
  · intro G Z V E y _ _ T e n ora cell s m rho A set v mat H H' h
    refine answers mat H H' h fun x => ⟨.ask rfl fun o _ q => .ret ⟨⟨q.1, q.2.trans (by norm_num)⟩, ?_⟩⟩
    have := T.hash (Cost.pack x)
    change 3 + (code x).size + 1 + (0 + E.toll (.inl (num (Cost.pack x)))) ≤ _ + y.g * ((num (Cost.pack x)).size / 1088 + 2); omega
  · intro G Z V E y _ _ T e n ora cell s m rho A set v mat toll H H' h
    refine answers mat H H' h fun x => ⟨.ask rfl fun o _ q => .ret ⟨⟨q.1, q.2.trans (by norm_num)⟩, ?_⟩⟩
    have := (toll x).trans_le (T.hash (Cost.pack x))
    change 3 + (1 + (code x).size + 1) + 1 + (0 + E.toll (.inl (pair (num 0) (code x)))) ≤ _ + y.g * ((num (Cost.pack x)).size / 1088 + 2); omega
end MoulinMajority.Adaptive.OnBytes.Code.Query
