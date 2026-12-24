import Common.Hops.Proof.On
import Common.OracleGames.Proof.ReprogramWhole
import Common.OracleGames.Proof.WholeTop
import Rime.Proof.OpenSessions.BoxSign
open Common Common.Hop
noncomputable section
namespace Rime
namespace Sess
namespace Box
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n} {g : Table ℓ W} {C' : PieceSet (setting ℓ W)} {y : ℕ → Ghost ℓ W} {s : State ℓ W} {L : Links ℓ W}
  {lo won : Bool} {b : Tries.State ℓ}
theorem goal_request (h : Core g C' y s L b) (i l free x) :
    Goal g C' (.request i l free x) s (mirror C' s L lo b.bound.length) (b, won) := by
  rcases hg : s.group with _ | G
  · exact goal_stay h (answer_request_none _ _ _ _ _ _ (.inl hg)) (answer_request_none _ _ _ _ _ _ (.inl hg))
  rcases he : s.shares i with _ | E
  · exact goal_stay h (answer_request_none _ _ _ _ _ _ (.inr he)) (answer_request_none _ _ _ _ _ _ (.inr (by simp [mirror, he])))
  have a : Asked g C' y s L b G E (i, l) (s.links (i, l)).offer (s.links (i, l)).other (L (i, l)).other :=
    ⟨h, hg, he, rfl, by rw [← (h.body G hg).offers]⟩
  have st : Steps g C' s L b won G E (i, l) (s.links (i, l)).offer (s.links (i, l)).other (L (i, l)).other free x := by
    cases x
    exacts [steps_offer a, steps_commit a _ _ _, steps_reveal a _ _ _ _ _ _, steps_sign a _ _ _]
  unfold Goal
  rw [answer_request _ _ _ _ _ _ hg he, answer_request (E := blind C' i E) _ _ _ _ _ _ (by exact hg) (by simp [mirror, he]),
    fixed_map, with_map]
  unfold Steps at st; rw [← a.link'] at st
  refine Le.map (Le.mono st ?_ fun _ d => .inr d)
  rintro ⟨⟨⟨r, o, n⟩, z⟩, K⟩ ⟨⟨⟨⟨r', o', n'⟩, z'⟩, K'⟩, b', won'⟩ ⟨e₁, e₂, e₃, y', c⟩
  dsimp only at e₁ e₂ e₃ c; subst e₁ e₂ e₃
  exact .inr ⟨rfl, y', _, _, rfl, c⟩
theorem goal (x) {t} (h : Sync g C' s t) : Goal g C' x s t.1 t.2 := by
  obtain ⟨s', b, won⟩ := t; obtain ⟨y, L, lo, e, h⟩ := h; dsimp only at e h; subst e
  cases x
  exacts [goal_s h _, goal_f h _, goal_tries h, goal_deal h _, goal_load h _ _ _, goal_name h _ _, goal_request h _ _ _ _]

theorem bytes_inj {a c : Dig} (h : a.bytes = c.bytes) : a = c := List.ofFn_injective h
theorem mem_points {pick : Key} {p : Fin ℓ.K → Option Pick} {k x} (h : x ∈ p k) (z : x.ctilde ≠ List.replicate 48 0) :
    ((live ℓ.K pick k : ℕ), x.point) ∈ points pick p :=
  List.mem_filterMap.2 ⟨k, List.mem_finRange k, by rw [Option.mem_def.1 h]; exact if_neg z⟩
theorem wins (h : Core g C' y s L b) {G} (hg : s.group = some G) {c : Win} (hc : c ≠ .strong) {msg x : Bytes} {K : Kept ℓ W}
    (a : Ext C' s.kept K) (cl : K.Clear) (mu : Dig) (lg : (.inr (tr g G ++ msg), mu) ∈ K.log) (hx : x.take 64 = mu.bytes)
    (weak : c = .weak → ∀ i S ct, (i, .bind S ct msg) ∉ s.log) (tries : c = .released → ¬ Given s.log msg x ∧ s.Backed) :
    Tries.Wins (c = .weak) b x := fun e he => by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 he
  have z := (h.body G hg).entries n e hn
  have same (q : x.take 64 = e.mu.bytes) : msg = (y n).msg := List.append_cancel_left (Sum.inr.inj
    (cl _ lg _ (a.log z.logged.2) ((bytes_inj (hx.symm.trans q)).trans z.mu)))
  cases c
  · rw [if_pos (by simp)]; exact fun q => weak rfl _ _ _ (same q ▸ z.bind)
  · rw [if_neg (by simp)]
    intro sg k p hp q
    by_contra ne
    obtain ⟨⟨sig, pa⟩, gi⟩ := z.signed sg
    have m := same (q ▸ z.head k p hp)
    refine (tries rfl).1 ⟨(y n).S, (y n).c.ct, _, fun j hj ho => ?_, (y n).i, z.hidden.mem.1, _, gi, q ▸ mem_points hp ne⟩
    obtain ⟨S, msg', bd⟩ := (tries rfl).2 _ pa j hj ho
    obtain ⟨c', e', lg'⟩ := (h.body G hg).binds j S _ msg' bd
    have e₁ := cl _ (a.log lg'.1) _ (a.log z.logged.1) e'
    simp only [Sum.inl.injEq, Point.ct.injEq, true_and] at e₁
    obtain ⟨e₂, rfl, -⟩ := e₁
    obtain rfl : msg' = (y n).msg := List.append_cancel_left (Sum.inr.inj (cl _ (a.log lg'.2) _ (a.log z.logged.2) (bytes_inj e₂)))
    exact m ▸ bd
  · exact absurd rfl hc
theorem ending_eq (c E) (o : Dealt.Output) {G} (hg : s.group = some G) : ∃ ok : Bool,
    fixed g (ending (left ℓ W) c E o s) = .pure (decide (E (ok && !s.lost) { s with
      kept := s.kept.note (.inr (tr g G ++ format o.1 o.2.1)) (B.take 64 (hash g (tr g G ++ format o.1 o.2.1))) })) ∧
    (ok → ∃ x ∈ Hop.eval (hash g) (pointOf call G.pk (format o.1 o.2.1) o.2.2.1 : P _),
      (c = .weak → ∀ i S ct, (i, .bind S ct (format o.1 o.2.1)) ∉ s.log) ∧ (c = .released → ¬ Given s.log (format o.1 o.2.1) x)) := by
  have pt (z) : fixed g (pointOf (left ℓ W).f G.pk (format o.1 o.2.1) z) = .pure (Hop.eval (hash g) (pointOf call G.pk (format o.1 o.2.1) z : P _)) := by
    rw [point_via, fixed_via (t := hash g) fun _ => rfl, fixed_eval _ (noDraw_point _ _ _)]
  unfold ending; rw [hg]
  simp only [Option.elim, verdict, fixed_bind, pt, PMF.pure_bind, fixed_ret]
  refine ⟨_, PMF.pure_bind .., fun ok => ?_⟩
  obtain ⟨-, x, hx, w⟩ := of_decide_eq_true ok
  exact ⟨x, hx, by rintro rfl; exact w, by rintro rfl; exact w⟩
theorem lost_ending (c : Win) (o) (d : Doom s) : fixed g (ending (left ℓ W) c (sharp c) o s) true = 0 := by
  rcases hg : s.group with _ | G
  · unfold ending; rw [hg]; simp [fixed_ret, sharp]
  obtain ⟨ok, e, -⟩ := ending_eq (g := g) c (sharp c) o hg
  rw [e, PMF.pure_apply, if_neg]
  intro w
  obtain ⟨a, a', -⟩ := of_decide_eq_true w.symm
  rcases d with d | d
  · simp [d] at a
  · exact d ⟨fun x hx y hy => a'.1 x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy), a'.2⟩
theorem last_le {c : Win} (hc : c ≠ .strong) (o : Dealt.Output) {t} (h : Sync g C' s t) :
    fixed g (ending (left ℓ W) c (sharp c) o s) true ≤ fixed (hash g) (boxLast call (c = .weak) (format o.1 o.2.1, o.2.2.1) t.2) true := by
  obtain ⟨s', b, won⟩ := t; obtain ⟨y, L, lo, e, h⟩ := h; dsimp only at e h; subst e
  rcases hg : s.group with _ | G
  · unfold ending; rw [hg]; simp [fixed_ret, sharp]
  obtain ⟨ok, e, v⟩ := ending_eq (g := g) c (sharp c) o hg
  rw [e, PMF.pure_apply]
  split
  swap
  · exact zero_le
  rename_i w
  obtain ⟨a, a', a''⟩ := of_decide_eq_true w.symm
  obtain ⟨x, hx, v₁, v₂⟩ := v (Bool.and_eq_true_iff.1 a).1
  have z := h.body G hg
  have key : b.key = some G.key := by rw [h.key, z.img]; rfl
  have pk : (⟨b.rho, b.A, high G.key⟩ : PK) = G.pk := by rw [h.rho, h.A, ← z.rho, ← z.A]; rfl
  unfold boxLast; cases won
  · simp only [key, Option.elim, pk, Bool.false_eq_true, if_false]
    rw [fixed_map, fixed_eval _ (noDraw_point _ _ _), PMF.pure_map, PMF.pure_apply, if_pos]
    refine (decide_eq_true ⟨by simp [h.lost], x, hx, wins h hg hc (ext_note ..) a'.1 _ List.mem_cons_self ?_ v₁ fun q => ⟨v₂ q, ?_⟩⟩).symm
    · rw [point_head _ _ _ _ x hx, take_bytes]; rfl
    · exact a''.resolve_left (by simp [q])
  · simp [fixed_ret]

def back : (z : Own ℓ W ⊕ Bytes) → Low ℓ W z.swap → Common.Two Own.Ans (fun _ => Out) z | .inl _, v => v | .inr _, v => v
theorem fixed_second {α : Type} (p : P α) : fixed (fun z => back z (g z.swap)) (second p) = fixed (hash g) p :=
  fixed_via (fun _ => rfl) p
theorem fixed_under : (fun z t => fixed (fun z => back z (g z.swap)) (Hop.under Own.Ans (boxHost W) z t)) = host g := by
  funext z t; rcases z with x | z
  · exact fixed_second _
  · rfl
def route : (z : Own ℓ W ⊕ Bytes) → Prog (Bytes ⊕ Own ℓ W) (Low ℓ W) (Common.Two Own.Ans (fun _ => Out) z) := fun z => back z <$> call z.swap
theorem route_serve {α β : Type} (p : Prog (Tries.Call ℓ ⊕ Own ℓ W) (Up ℓ W) α) (f : α × Held ℓ → β) (t) :
    fixed g ((f <$> p.serve (Hop.under Own.Ans (boxHost W)) t).via route) = (lawWith (host g) p t).map f := by
  refine (fixed_route g Sum.swap back _).trans ?_
  rw [fixed_map, fixed_serve, fixed_under]
theorem route_second {α : Type} (p : P α) : fixed g ((second p).via route) = fixed (hash g) p :=
  (fixed_route g Sum.swap back _).trans (fixed_second p)
theorem core_start (rho A ks vs) : Core g C' y (.start rho A ks vs) (fun _ => ⟨none, none⟩) ⟨rho, A, none, none, [], false, []⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, nofun, nofun, ⟨nofun, fun _ _ _ _ h => absurd rfl h⟩, fun _ => ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩, nofun⟩
instance (z : Bytes ⊕ Own ℓ W) : Countable (Low ℓ W z) := by
  rcases z with _ | x | _
  · infer_instance
  · cases x <;> infer_instance
  · infer_instance
end Box
open Classical Shared.Games Shared.GamesRime Common Rime.Sess.Box in
theorem boxes (T : Tools) : Boxes := fun ℓ W C' c B fit hc => by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin ℓ.n))) (n := ℓ.t) (by simpa using fit.fits)
  let y : ℕ → Ghost ℓ W := fun _ => ⟨W.h, ⟨S, hS⟩, ⟨0, 0, 0, 0, 0⟩, [], 0⟩
  refine le_trans ?_ (comp_on (toTries C') fipsLaw boxFirst (boxHost W) (boxLast call (c = .weak)) B).ge
  refine le_trans ?_ (on_via (ν := laws Own.law fipsLaw) (ν' := laws fipsLaw Own.law) (V' := Low ℓ W) route
    (fun p => T.tables.1 _ _ _ _ _ _ _ Sum.swap back p Sum.swap_leftInverse.injective
      (by rintro (_ | _) <;> exact PMF.map_id _)) _ _ _ B).le
  refine on_le_doom _ Doom (fun g => Sync g C') (fun g => ?_) (fun g x s d => leaves_fixed (doom_stays x d))
    (fun g o s d => lost_ending c o d) (fun g x s t _ h F F' a d => ?_) (fun g o s t h => ?_) B
  · show Le _ ((unif (Key × Mat)).bind _) _ _
    rw [Reprogram.unif_prod]
    refine Le.bind fun rho _ => Le.bind fun A _ => Le.bind fun ks _ => ?_
    exact Le.pure (.inr ⟨rfl, y, _, false, rfl, core_start ..⟩)
  · refine le_trans ?_ (congrArg (avg · F') (route_serve (answer caller C' x t.1) (fun r => (r.1.1, r.1.2, r.2)) t.2)).ge
    rw [avg_map]
    exact goal x h F _ (fun _ _ e => a _ _ e) d
  · exact (last_le hc o h).trans (congrArg (· true) (route_second _)).ge
end Sess
end Rime
