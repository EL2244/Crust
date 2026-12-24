import Refine.Stateless.Proof.Forger.Move
import Refine.Stateless.Proof.Forger.Places
import Refine.Nunatak.Proof.Link.Guessed
/-! # The forger wins whenever a forgery is noted -/
noncomputable section
namespace Refine.Stateless.Code.Forger
open Aeneas Aeneas.Std Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function Finset
open Refine.Nunatak.Code (Holder LinkAsk holder closed macWins macGame odds_draw odds_of_leaves odds_of_never leaves_serve_inv
  leaves_bind leaves_mono pr_zero Word)
open scoped ENNReal
local notation "odds" => Refine.Nunatak.Code.odds

variable {J : Party} {M : Names} {d : Drawn} {pair : Party → Fin 32 → Fin 256} {a : Rho × Mat} {k : Pair} {n : Named}
  {key : Party → KeyPiece} {F : Pieces} {κ : Party → Party → TagKey} {α : Type}
theorem won_stays (P : Asking α) {S : Holder} (h : S.won = true) : Leaves (·.2.won = true) (P.serve (holder M.mac) S) :=
  leaves_serve_inv (I := fun S : Holder => S.won = true) (fun x S h => by
    cases x
    · intro b; show Holder.won (ite _ _ _) = true; split <;> exact h
    · exact h
    · show (_ || _) = true; simp [h]) P h
/-- The holder after more tags on these points. -/
def More (S S' : Holder) (l : List Point) : Prop := S'.keys = S.keys ∧ S'.won = S.won ∧ ∀ p ∈ S'.tagged, p ∈ S.tagged ∨ p ∈ l
theorem fetch_serve (made) (S : Holder) : ∃ S', (fetch J M made).serve (holder M.mac) S = pure (table J M S made, S') ∧
    More S S' (points J M made) := by
  unfold fetch table
  change ∃ S', ((points J M made).mapM _ : Asking _).serve _ _ = _ ∧ _
  induction points J M made generalizing S with
  | nil => exact ⟨S, rfl, rfl, rfl, fun _ => .inl⟩
  | cons p l ih =>
    obtain ⟨S', e, x, y, z⟩ := ih { S with tagged := if (S.keys.lookup p.1).isSome then p :: S.tagged else S.tagged }
    refine ⟨S', ?_, x, y, fun q hq => (z q hq).elim (fun w => ?_) fun w => .inr (.tail _ w)⟩
    · rw [List.mapM_cons]
      refine Eq.trans (b := (List.mapM _ l >>= fun m => pure (_ :: m) : Asking _).serve _ _) rfl ?_
      rw [serve_seq, e]; rfl
    · dsimp only at w
      split at w
      exacts [(List.mem_cons.1 w).elim (fun w => .inr (w ▸ .head _)) .inl, .inl w]
variable (J M d) in
/-- The holder beside the notes, before a win. -/
def Rel (S : Holder) (N : Notes) : Prop := Keyed J d S.keys ∧ (∀ p ∈ S.tagged, p ∈ points J M N.made) ∧ Sound J N.made ∧ N.forged = false
theorem relay_cases {S N} (r : Rel J M d S N) (m : Move) (b : Book) : let g := guess J M a (image a.2 k) N m
    let R (Z : Seals) := (relay a (image a.2 k) J n Z (Expands a.1) m N).serve (bookHost a k J key F κ) b
    let Z (made) := byName J M pair (table J M S made) (g.elim [] (·.2))
    (∃ x ∈ g, Hits J M S N x) ∨ ∃ x x', R (seals M J pair d) = pure x ∧ R (Z N.made) = pure x' ∧ x'.1.2.made = x.1.2.made ∧
      R (Z x.1.2.made) = pure x ∧ Widens J N x.1.2 := by
  intro g R Z
  by_cases h : Expands a.1
  swap
  · exact .inr ⟨_, _, by simp only [R, relay, if_neg h]; rfl, by simp only [R, relay, if_neg h]; rfl, rfl,
      by simp only [R, relay, if_neg h]; rfl, widens_of ⟨rfl, rfl⟩⟩
  obtain ⟨ρ, run⟩ : ∃ ρ : _ → m.Reply, ∀ Z {x}, semB a k J key F κ (answer a (image a.2 k) J n Z m) N b = pure x →
      R Z = pure ((ρ x.1.1, x.1.2), x.2) := by
    cases m <;> refine ⟨said, fun Z x e => ?_⟩ <;> simp only [R, relay, if_pos h, serve_map] <;>
      exact (congrArg _ e).trans rfl
  cases hm : m.isAttempts
  · obtain ⟨φ, N', b', e, w, l⟩ := (loc_answer (J := J) a (image a.2 k) n m hm).out N b
    refine .inr ⟨_, _, run _ (e _), run _ (e _), rfl, ?_, w⟩
    rw [l _ _ (agree (y := g.elim [] (·.2)) r.1 (w.2.2 r.2.2.1))]
    exact run _ (e _)
  · cases m <;> try cases hm
    refine (attempts_cases (pair := pair) (n := n) (key := key) (F := F) (κ := κ) (b := b) r.1 r.2.2.1 _ _ _).imp id
      fun ⟨x, e, e', w⟩ => ⟨_, _, run _ e, run _ e', rfl, ?_, widens_of w⟩
    dsimp only [Z]
    rw [w.1]; exact run _ e'
theorem table_keys {S S' : Holder} (h : S'.keys = S.keys) (made) : table J M S' made = table J M S made := by
  simp only [table, Holder.mac, h]
theorem closed_pure {σ : Type} (x : α) (h : (y : LinkAsk) → σ → world.Prog (y.Reply × σ)) (S : σ) {β : Type} (f : α → Asking β) :
    (closed (pure x) >>= f).serve h S = (f x).serve h S := rfl
theorem move_cases {S} {u : Notes × Book} (r : Rel J M d S u.1) (m : Move) :
    let P := (asking J M a (image a.2 k) n pair (bookHost a k J key F κ) m u).serve (holder M.mac) S
    Leaves (·.2.won = true) P ∨ ∃ x S', joint a k J n (seals M J pair d) key F κ (Expands a.1) m u = pure x ∧ P = pure (x, S') ∧
      Rel J M d S' x.2.1 := by
  intro P
  obtain ⟨S₁, e₁, k₁, t₁, w₁⟩ : ∃ S₁, ((guess J M a (image a.2 k) u.1 m).elim (pure ()) fun g =>
      (fun _ => ()) <$> call (R := LinkAsk.Reply) (.test g.1.1 g.1.2.1 g.1.2.2 g.2) : Asking Unit).serve (holder M.mac) S = pure ((), S₁) ∧
      S₁.keys = S.keys ∧ S₁.tagged = S.tagged ∧ ∀ x ∈ guess J M a (image a.2 k) u.1 m, Hits J M S u.1 x → S₁.won = true := by
    cases guess J M a (image a.2 k) u.1 m with
    | none => exact ⟨S, rfl, rfl, rfl, nofun⟩
    | some g =>
      refine ⟨_, rfl, rfl, rfl, fun x e h => ?_⟩
      cases e
      have : g.1 ∉ S.tagged := fun z => h.1 (r.2.1 _ z)
      simp [h.2, this]
  simp only [P, asking]
  rw [serve_seq, e₁, pure_bind]
  rcases relay_cases (pair := pair) (a := a) (k := k) (n := n) (key := key) (F := F) (κ := κ) r m u.2 with
    ⟨x, e, h⟩ | ⟨x, x', e, e', em, e'', w⟩
  · exact .inl (won_stays _ (w₁ x e h))
  beta_reduce at e e' e''
  obtain ⟨S₂, e₂, k₂, -, t₂⟩ := fetch_serve (J := J) (M := M) u.1.made S₁
  obtain ⟨S₃, e₃, k₃, -, t₃⟩ := fetch_serve (J := J) (M := M) x.1.2.made S₂
  refine .inr ⟨(x.1.1, x.1.2, x.2), S₃, by rw [joint, e]; rfl, ?_, (k₃.trans (k₂.trans k₁)) ▸ r.1, fun p hp => ?_,
    w.2.2 r.2.2.1, w.1.trans r.2.2.2⟩
  · rw [serve_seq, e₂, pure_bind, table_keys k₁]
    dsimp only
    rw [e', closed_pure, em, serve_seq, e₃, pure_bind, table_keys (k₂.trans k₁)]
    dsimp only
    rw [e'']; rfl
  · exact (t₃ p hp).elim (fun z => points_mono w.2.1 ((t₂ p z).elim (fun z => r.2.1 p (t₁ ▸ z)) id)) id
theorem stage_le (P : Prog Move Move.Reply α) {S} {u : Notes × Book} (r : Rel J M d S u.1) :
    odds ((·.2.1.forged = true) <$> P.serve (joint a k J n (seals M J pair d) key F κ (Expands a.1)) u) ≤
      odds ((·.2.won = true) <$> (P.serve (asking J M a (image a.2 k) n pair (bookHost a k J key F κ)) u).serve (holder M.mac) S) := by
  induction P generalizing S u with
  | ret x => exact (odds_of_never (p := Prog.ret (x, u)) (by simp [Leaves, r.2.2.2])).trans_le zero_le
  | draw l f ih =>
    exact (odds_draw _ l _).trans_le ((ENNReal.tsum_le_tsum fun x => mul_le_mul_right (ih x r) _).trans_eq (odds_draw _ l _).symm)
  | ask m f ih =>
    show odds (_ <$> (joint _ _ _ _ _ _ _ _ _ m u >>= _)) ≤ odds (_ <$> (asking _ _ _ _ _ _ _ m u >>= _).serve _ _)
    rw [serve_seq]
    rcases move_cases (pair := pair) (a := a) (k := k) (n := n) (key := key) (F := F) (κ := κ) r m with w | ⟨x, S', e, e', r'⟩
    · exact (PMF.coe_le_one _ _).trans_eq (odds_of_leaves (leaves_bind w fun _ h => won_stays _ h)).symm
    · rw [e, e']; exact ih _ r'

/-! ## The six keys -/

theorem opened (l : List Place) (hl : l.Nodup) (P : Asking α) (E : α × Holder → Prop) (S : Holder)
    (h : ∀ i ∈ l, S.keys.lookup (nameOf i) = none) :
    odds (E <$> (((l.map nameOf).forM fun id => call (R := LinkAsk.Reply) (.fresh id)) >>= fun _ => P).serve (holder M.mac) S) =
      mean (unif (Place → Word)) fun v =>
        odds (E <$> P.serve (holder M.mac) { S with keys := l.reverse.map (fun i => (nameOf i, v i)) ++ S.keys }) := by
  induction l generalizing S with
  | nil => exact (mean_const _ _).symm
  | cons i l ih =>
    obtain ⟨n, hl⟩ := List.nodup_cons.1 hl
    rw [redraw i]
    refine (odds_draw _ _ _).trans (tsum_congr fun x => congrArg _ ?_)
    have := ih hl { S with keys := (nameOf i, x) :: S.keys } fun j hj => by
      simp [List.lookup_cons, beq_false_of_ne (nameOf_inj.ne fun e : j = i => n (e ▸ hj)), h j (.tail _ hj)]
    refine Eq.trans ?_ (this.trans (congrArg _ (funext fun v => ?_)))
    · show odds (E <$> Prog.serve _ _ (if (S.keys.lookup (nameOf i)).isSome then S else _)) = _
      rw [h i (.head _)]; rfl
    · rw [List.reverse_cons, List.map_append, List.append_assoc, List.map_congr_left (l := l.reverse)
        (f := fun j => (nameOf j, update v i x j)) (g := fun j => (nameOf j, v j)) fun j hj => by
          rw [update_of_ne fun e : j = i => n (e ▸ List.mem_reverse.1 hj)]]
      simp
/-- The draw of the game from the keys by place. -/
def drawn : (Place → Word) ≃ Drawn := (Equiv.sumArrowEquivProdArrow _ _ _).trans (.prodCongr (.refl _) (Equiv.curry _ _ _))
theorem keyed (v : Place → Word) : Keyed J (drawn v) ((places J).reverse.map (fun i => (nameOf i, v i)) ++ []) := by
  have look (l : List Place) {i} (h : i ∈ l) : (l.map (fun i => (nameOf i, v i)) ++ []).lookup (nameOf i) = some (v i) := by
    induction l with
    | nil => cases h
    | cons j l ih =>
      by_cases e : i = j
      · subst e; simp
      · simpa [List.lookup_cons, beq_false_of_ne (nameOf_inj.ne e)] using ih ((List.mem_cons.1 h).resolve_left e)
  refine ⟨fun e a b => ?_, fun i a l b c x y => ?_⟩
  · obtain ⟨⟨_, h, rfl⟩, z⟩ := cookie_place J e a b
    exact z ▸ look _ (List.mem_reverse.2 h)
  · obtain ⟨⟨_, h, rfl⟩, z⟩ := pair_place J i a l b c x y
    exact z ▸ look _ (List.mem_reverse.2 h)

/-! ## The claims -/

theorem asking_calls {o : LinkAsk → Bool} (ho : ∀ x y z, o (.tag x y z) = false) (t h) (m : Move) (u) {c : ℕ}
    (hc : ∀ g ∈ guess J M a t u.1 m, (o (.test g.1.1 g.1.2.1 g.1.2.2 g.2)).toNat ≤ c) : (asking J M a t n pair h m u).Calls o c := by
  have shut {β : Type} (x : world.Prog β) : (closed x).Calls o 0 :=
    Prog.Calls.via (k := 0) (o := fun _ => false) (fun x => x.elim) (.none x 0)
  have tags (made) : (fetch J M made).Calls o 0 := by
    unfold fetch
    generalize List.flatMap _ made = l
    induction l with
    | nil => trivial
    | cons p l ih => rw [List.mapM_cons]; exact (Prog.Calls.map (.call_zero (ho ..) 0)).bind fun _ => ih.bind (b := 0) fun _ => .pure _ _
  refine Prog.Calls.bind (b := 0) ?_ fun _ => (tags _).bind (b := 0) fun _ => (shut _).bind (b := 0) fun _ =>
    (tags _).bind (b := 0) fun _ => (shut _).bind (b := 0) fun _ => trivial
  revert hc
  cases guess J M a t u.1 m with
  | none => exact fun _ => trivial
  | some g => exact fun hc => .map ((Prog.Calls.call _).mono (hc g rfl))
theorem fresh_calls (o : LinkAsk → Bool) {c : ℕ} (hc : ∀ x, (o (.fresh x)).toNat ≤ c) (l : List Bytes) :
    (l.forM fun id => call (R := LinkAsk.Reply) (.fresh id) : Asking _).Calls o (l.length * c) := by
  induction l with
  | nil => trivial
  | cons x l ih => exact (((Prog.Calls.call _).mono (hc x)).bind fun _ => ih).mono (by rw [List.length_cons, Nat.succ_mul]; omega)
set_option synthInstance.maxSize 2048 in
theorem forged : Forged := by
  intro M J β A
  refine ⟨?_, .sample_bind fun rho => .sample_bind fun s => .sample_bind fun ⟨n, pair, x⟩ => ?_,
    fun m hA => .sample_bind fun rho => .sample_bind fun s => .sample_bind fun ⟨n, pair, x⟩ => ?_⟩
  · rw [forgery, chance_eq, macWins, macGame, Functor.map_map]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    simp only [fullRun, forger, matrix_eq, _root_.map_bind, bind_map_left, Functor.map_map, bind_pure_comp, law_seq,
      mean_bind, mean_map]
    refine le_of_le_of_eq (mean_mono _ fun rho _ => ?_) (odds_draw _ _ _).symm
    refine le_of_le_of_eq (mean_mono _ fun s _ => ?_) (odds_draw _ _ _).symm
    refine le_of_le_of_eq (mean_mono _ fun ⟨n, pair, x⟩ _ => ?_) (odds_draw _ _ _).symm
    refine le_of_le_of_eq ?_ ((names_eq J).1 ▸ opened (M := M) (places J) (names_eq J).2.1 _ _ ⟨[], [], 0, false⟩ fun _ _ => rfl).symm
    rw [← mean_unif_congr drawn]
    refine mean_mono _ fun v _ => ?_
    refine le_of_le_of_eq (mean_mono _ fun own _ => ?_) (odds_draw _ _ _).symm
    refine le_of_le_of_eq (mean_mono _ fun κ _ => ?_) (odds_draw _ _ _).symm
    have := stage_le (J := J) (M := M) (pair := pair) (a := (rho, expand rho)) (k := s) (n := n)
      (key := update n.key J ((modq s.1, modq s.2) - ∑ j ∈ univ.erase J, n.key j))
      (F := fun l ν => (update (n.pieces l ν).1 J (own l ν).1, fun i => update ((n.pieces l ν).2 i) J ((own l ν).2 i)))
      (κ := update n.tagKey J κ) (A.rest x fun W => keyTags (update n.tagKey J κ J W)
        (update n.key J ((modq s.1, modq s.2) - ∑ j ∈ univ.erase J, n.key j) W))
      (S := ⟨_, [], 0, false⟩) (u := (⟨[], 0, [], false⟩, ⟨∅, ∅, ∅⟩)) ⟨keyed v, nofun, nofun, rfl⟩
    refine le_of_eq_of_le ?_ (this.trans_eq ?_)
    · rw [through, serve_serve_pair, Functor.map_map]; rfl
    · show _ = odds (_ <$> Prog.serve _ (_ >>= fun _ => pure ()) _)
      rw [bind_pure_comp, serve_map, Functor.map_map]; rfl
  · refine Prog.Calls.bind_le (a := 6) (b := 0) ((fresh_calls _ (c := 1) (fun _ => le_rfl) (heldNames J)).mono ?_)
      (fun _ => .sample_bind fun own => .sample_bind fun κ => ?_) le_rfl
    · rw [(names_eq J).1, List.length_map, (names_eq J).2.2]
    · exact (Prog.Calls.serve (k := 0) (o := fun _ => false) (fun m u => asking_calls (fun _ _ _ => rfl) _ _ m u fun _ _ => le_rfl)
        (.none _ 0) _).bind (b := 0) fun _ => .pure _ _
  · refine Prog.Calls.bind_le (a := 0) (b := m) (fresh_calls _ (c := 0) (fun _ => le_rfl) (heldNames J))
      (fun _ => .sample_bind fun own => .sample_bind fun κ => ?_) (zero_add _).le
    refine ((Prog.Calls.serve (k := 1) (fun x u => asking_calls (fun _ _ _ => rfl) _ _ x u fun g hg => ?_) (hA _ _) _).bind (b := 0)
      fun _ => .pure _ _).mono (by omega)
    cases x <;> first | exact le_rfl | cases hg
theorem tests_le (mac) (P : Asking α) {m} (h : P.Calls (· matches .test ..) m) (S : Holder) :
    Leaves (·.2.tests ≤ S.tests + m) (P.serve (holder mac) S) := by
  induction P generalizing S m with
  | ret x => exact Nat.le_add_right _ _
  | draw l f ih => exact fun b => ih b (h b) S
  | ask x f ih =>
    cases x with
    | fresh id => exact fun b => leaves_mono (ih _ (h.2 _) _) fun r z => z.trans_eq (by split <;> rfl)
    | tag id label data =>
      exact ih _ (h.2 _) { S with tagged := if (S.keys.lookup id).isSome then (id, label, data) :: S.tagged else S.tagged }
    | test => exact leaves_mono (ih _ (h.2 _) _) fun r z => z.trans (by have := h.1; simp at this ⊢; omega)
theorem securePrf_of (h : Secure) : SecurePrf := fun W C M J A N m n L hM hn hm hL => by
  obtain ⟨a, b⟩ := h W C M J A N m n L hM hn hL
  obtain ⟨c, -, e⟩ := forged M J _ A
  have g := Nunatak.Code.guessed M.mac (macForger J M A) m
  have z : Nunatak.Wire.world.Pr ((m < ·.tests) <$> macGame M.mac (macForger J M A)) = 0 := by
    rw [macGame, Functor.map_map]
    exact pr_zero (leaves_mono (tests_le _ _ (e m hm) _) fun r x => by simpa using x)
  rw [z, add_zero] at g
  exact ⟨c.trans g, by linarith, by linarith [b hm]⟩

end Refine.Stateless.Code.Forger
