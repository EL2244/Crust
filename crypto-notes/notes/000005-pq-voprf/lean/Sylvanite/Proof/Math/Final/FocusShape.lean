import Sylvanite.Spec.Final.RedFocus
import Sylvanite.Proof.Math.Final.PwBound
import Sylvanite.Proof.Math.Final.SlimCost
import Sylvanite.Proof.Math.Final.IdealOmu
/-! The calls of `focus`, and the shape of its slim form. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {S : Scheme Q R Leak}
  {B : M.Adv Pw (Pw.Ans Leak) Bytes} {u n : ℕ}

def _root_.Sylvanite.Final.Srv.wCorrupt : Srv → ℕ | .corrupt _ => 1 | _ => 0
section
variable {G : Type} {RG : G → Type} {c : ∀ q : Srv, M.Adv G RG (q.Ans Leak)}
  {W : (M.E ⊕ Q) ⊕ G → ℕ}

theorem cost_on {β} {a : M.Adv G RG β} {m} (h : a.Cost W m) (s : Focus) (i d) :
    (s.on i a d).Cost W m := by
  unfold Focus.on; split_ifs; exacts [h.map _, .pure ..]

theorem cost_focusSrv {v : Srv → ℕ}
    (hv : ∀ q, (∀ s, q ≠ .key s) → (∀ i, q ≠ .corrupt i) → (c q).Cost W (v q))
    (h₁ : ∀ i j t x, v (.start i t x) ≤ v (.start j t x)) (made secs q s) :
    (focusSrv c u made secs q s).Cost W (v q) := by
  cases q <;> simp only [focusSrv] <;> first
    | exact .pure .. | exact cost_on (hv _ (by simp) (by simp)) ..
    | exact ((hv _ (by simp) (by simp)).mono (h₁ ..)).map _ | exact (hv _ (by simp) (by simp)).map _

theorem cost_opening {a} (h : (c (.key none)).Cost W a) (h' : ∀ j, (c (.corrupt j)).Cost W 0) {α}
    {k : _ → _ → M.Adv G RG α} {m} (hk : ∀ a b, (k a b).Cost W m) :
    (opening c u n k).Cost W (u * a + m) := by
  refine Cost.bind ?_ fun made => Cost.bind' (n := 0) ?_ (fun _ => hk made _) (by simp)
  · induction u with
    | zero => exact .pure ..
    | succ u ih => exact (ih.bind fun _ => h.map _).mono (by simp [add_mul])
  · induction butOne u n with
    | nil => exact .pure ..
    | cons j l ih =>
      rw [List.mapM_cons]
      exact Cost.bind (m := 0) (h' j) fun _ => Cost.bind (m := 0) ih fun _ => .pure ..
end

theorem cost_focusStep {W : (M.E ⊕ Q) ⊕ Pw → ℕ} {v : Pw → ℕ} (hv : ∀ q, (∀ s, q ≠ .srv (.key s)) →
    (∀ i, q ≠ .srv (.corrupt i)) → W (.inr q) ≤ v q)
    (h₁ : ∀ i j t x, v (.srv (.start i t x)) ≤ v (.srv (.start j t x)))
    (h₂ : ∀ i j t, v (.start i t) ≤ v (.start j t)) (made secs q s) :
    (focusStep (M := M) (Leak := Leak) u made secs q s).Cost W (v q) := by
  have c : ∀ q, (∀ s, q ≠ .srv (.key s)) → (∀ i, q ≠ .srv (.corrupt i)) →
      (pwCall q : M.Adv Pw (Pw.Ans Leak) _).Cost W (v q) := fun q a b => (Cost.ask _).mono (hv q a b)
  cases q <;> simp only [focusStep]
  · exact cost_focusSrv (v := fun q => v (.srv q))
      (fun q a b => c _ (by simpa using a) (by simpa using b)) h₁ ..
  all_goals first
    | exact cost_on (c _ (by simp) (by simp)) .. | exact ((c _ (by simp) (by simp)).mono (h₂ ..)).map _
    | exact (c _ (by simp) (by simp)).map _

theorem calls_focus {w : Pw → ℕ} {m} (h₀ : w (.srv (.key none)) = 0)
    (h' : ∀ j, w (.srv (.corrupt j)) = 0)
    (h₁ : ∀ i j t x, w (.srv (.start i t x)) ≤ w (.srv (.start j t x)))
    (h₂ : ∀ i j t, w (.start i t) ≤ w (.start j t)) (h : Calls B w m) : Calls (focus u n B) w m := by
  have c : ∀ q, Calls (pwCall q : M.Adv Pw (Pw.Ans Leak) _) w (w q) := fun q => Calls.call ..
  refine Cost.mono (cost_opening (c := fun q => pwCall (.srv q)) (a := 0) (m := m) ((c _).mono h₀.le) (fun j => (c _).mono (h' j).le)
    fun _ _ => ?_) (by simp)
  exact (Calls.wrap (cost_focusStep (fun _ _ _ => le_rfl) h₁ h₂ _ _) h _).map _

theorem focus_bound {qH qK qU qE qF qV qS qN mL mS mF}
    (h : PwBound B qH qK qU qE qF qV qS qN mL mS mF) :
    PwBound (focus u n B) qH u qU qE qF qV qS qN mL mS mF := by
  have k : ∀ {w : Pw → ℕ} {m}, w (.srv (.key none)) = 0 → (∀ j, w (.srv (.corrupt j)) = 0) →
      (∀ i j t x, w (.srv (.start i t x)) = w (.srv (.start j t x))) →
      (∀ i j t, w (.start i t) = w (.start j t)) → Calls B w m → Calls (focus u n B) w m :=
    fun a b c d => calls_focus a b (fun _ _ _ _ => (c ..).le) fun _ _ _ => (d ..).le
  refine ⟨?_, ?_, k rfl ?_ ?_ ?_ h.upkeep, k rfl ?_ ?_ ?_ h.eval, k rfl ?_ ?_ ?_ h.value,
    k rfl ?_ ?_ ?_ h.check, k rfl ?_ ?_ ?_ h.session, k rfl ?_ ?_ ?_ h.finish,
    k rfl ?_ ?_ ?_ h.load, k rfl ?_ ?_ ?_ h.start, k rfl ?_ ?_ ?_ h.close⟩
  · exact (cost_opening (a := 0) (Cost.ask _) (fun _ => Cost.ask _) fun _ _ => (Hashes.wrap
      (w := fun _ => 0) (cost_focusStep (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      (fun _ _ _ => le_rfl) _ _) h.hash (Calls.zero B) _).map _).mono (by simp)
  · refine (cost_opening (a := 1) (Cost.ask _) (fun _ => Cost.ask _) fun _ _ => (Calls.wrap
      (w := fun _ => 0) (cost_focusStep ?_ (fun _ _ _ _ => le_rfl) (fun _ _ _ => le_rfl) _ _) (Calls.zero B) _).map
      _).mono (by simp)
    rintro ((_ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _) a - <;>
      first | exact le_rfl | exact absurd rfl (a _)
  all_goals intros; rfl

variable (X : S.ClientSim)

theorem calls_blank {w : Srv → ℕ} {v : Pw → ℕ} (h₀ : ∀ q, w q ≤ v (.srv q))
    (h₁ : ∀ i t x, w (.value i t x) ≤ v (.steal i t))
    (h₂ : ∀ i t x, w (.session i t (List.replicate S.nOut x) false) ≤ v (.watch i t))
    (h₃ : ∀ i t x, w (.start i t x) ≤ v (.start i t)) (q s) :
    Calls (blankVictim (M := M) X q s) w (v q) := by
  have c : ∀ q, Calls (call q : M.Adv Srv (Srv.Ans Leak) _) w (w q) := fun q => Calls.call ..
  obtain ⟨pw, b, st, cl⟩ := s
  cases q with
  | cli q => exact ((Calls.alone _ _).mono (Nat.zero_le _)).map _
  | srv q => exact (((c q).mono (h₀ q)).map _).map _
  | enrol D => cases pw; exacts [(Calls.coin _ _ _).map _, .pure ..]
  | steal i t => cases pw; exacts [.pure .., ((c _).mono (h₁ ..)).map _]
  | watch i t => cases pw; exacts [.pure .., (((c _).mono (h₂ ..)).map _).map _]
  | start i t => cases pw; exacts [.pure .., (((c _).mono (h₃ ..)).map _).map _]

variable (L : S.Last) (E : S.Echo X) (g : ℕ) (p : ℝ≥0∞)

/-- The secrets as the slim form passes them on, and the book after the opening. -/
def kept (u n : ℕ) (made : List (Given Leak)) (secs : List (Option Bytes)) : List (ℕ × Option Bytes) :=
  (butOne u n).zip (List.zipWith (fun j r => (made.getD j ([], none)).2.bind fun _ => r)
    (butOne u n) secs)
def openBook (u n : ℕ) : Book := { keys := u, corrupt := (butOne u n).reverse }

section
variable {G σ : Type} {RG : G → Type} {c : ∀ q : Srv, M.Adv G RG (q.Ans Leak)}
  {h : ∀ q, σ → M.Adv Srv (Srv.Ans Leak) (RG q × σ)} (bk : Book → σ)
  (hc : ∀ q b, wrap h (c q) (bk b) = (fun r => (r, bk (S.note b q r))) <$> srv q)
include hc

theorem wrap_keysBy (u) : wrap h (keysBy c u) (bk {}) = (·, bk { keys := u }) <$> newKeys u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    simp only [keysBy, newKeys, wrap_bind, ih, bind_map_left, map_bind, wrap_map, hc, Functor.map_map]
    rfl

theorem wrap_corrupts (u) (l : List ℕ) (hl : ∀ j ∈ l, j < u) (cs) :
    wrap h (l.mapM fun j => c (.corrupt j)) (bk { keys := u, corrupt := cs }) =
      (·, bk { keys := u, corrupt := l.reverse ++ cs }) <$> l.mapM fun j => srv (.corrupt j) := by
  induction l generalizing cs with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mapM_cons, wrap_bind, hc, bind_map_left, note, hl j (by simp), if_true,
      ih fun a ha => hl a (by simp [ha]), map_bind, List.reverse_cons, List.append_assoc]
    rfl

theorem wrap_opening {β} (k : _ → _ → M.Adv G RG β) : wrap h (opening c u n k) (bk {}) =
    opening srv u n fun made secs => wrap h (k made secs) (bk (openBook u n)) := by
  have e : ∀ u, keysBy (M := M) (Leak := Leak) srv u = newKeys u := fun u => by
    induction u with
    | zero => rfl
    | succ u ih => simp only [keysBy, newKeys, ih]
  simp only [opening, wrap_bind, wrap_keysBy bk hc, bind_map_left, e]
  congr 1; funext made
  erw [wrap_corrupts bk hc u _ (fun j hj => List.mem_range.1 (List.mem_filter.1 hj).1) []]
  simp only [bind_map_left, List.append_nil]; rfl
end

omit g p in
theorem slim_opening {β} {made : List (Given Leak)} (hm : made.length = u)
    (k : _ → _ → M.Adv Srv (Srv.Ans Leak) β) :
    S.slimRest L X E (opening srv u n k) made = (butOne u n).mapM (fun j => srv (.corrupt j)) >>=
      fun secs => Prod.fst <$> wrap (S.slimCall L X E made) (k made (kept u n made secs))
        { live := made.map Prod.snd } := by
  have a : ∀ v ≤ made.length, wrap (S.slimCall (M := M) L X E made) (keysBy srv v) {} =
      pure (made.take v, { live := (made.take v).map Prod.snd }) := fun v hv => by
    induction v with
    | zero => rfl
    | succ v ih =>
      simp only [keysBy, wrap_bind, ih (by omega), pure_bind, wrap_map, srv]
      erw [wrap_call]
      have : made[v]? = some made[v] := List.getElem?_eq_getElem hv
      have l : (made.take v).length = v := List.length_take_of_le (by omega)
      simp only [slimCall, Slim.give, List.take_add_one, this, Option.any_none, List.length_map, l,
        List.getD_eq_getElem?_getD, Option.getD_some, Option.toList, List.map_append]
      rfl
  have b : ∀ l : List ℕ, (∀ j ∈ l, j < made.length) → wrap (S.slimCall (M := M) L X E made)
      (l.mapM fun j => srv (.corrupt j)) { live := made.map Prod.snd } =
      (fun secs => (List.zipWith (fun j r => (made.getD j ([], none)).2.bind fun _ => r) l secs,
        { live := made.map Prod.snd })) <$> l.mapM fun j => srv (.corrupt j) := fun l hl => by
    induction l with
    | nil => rfl
    | cons j l ih =>
      have hj := hl j (by simp)
      simp only [List.mapM_cons, wrap_bind, srv]
      erw [wrap_call]
      simp only [slimCall, List.length_map, hj, if_true, bind_map_left, srv] at ih ⊢
      simp only [ih fun a ha => hl a (by simp [ha]), bind_map_left, map_bind]
      have : ({ live := made.map Prod.snd } : S.Slim X).key j = (made.getD j ([], none)).2 := by
        simp [Slim.key, hj]
      simp only [this]; rfl
  subst hm
  simp only [slimRest, opening, wrap_bind, a _ le_rfl, pure_bind, List.take_length]
  erw [b _ fun j hj => List.mem_range.1 (List.mem_filter.1 hj).1]
  simp only [bind_map_left, map_bind]
  rfl

theorem pwPrf_focus : pwPrf X g p (focus u n B) = opening srv u n fun made secs =>
    X.mute.named g p <$> wrap (blankVictim X) (Prod.fst <$> wrap (focusStep u made secs) B {})
      { book := openBook u n } := by
  rw [pwPrf, focus]
  erw [wrap_opening (S := S) (fun b => ({ book := b } : X.mute.Victim)) fun q b => by
    unfold pwCall; erw [wrap_call]
    simp only [blankVictim, victim, noted, Functor.map_map]
    cases q <;> rfl]
  simp only [opening, map_bind]

/-! ### Forgers -/
section Omu
omit g p
variable {α : Type}

omit X L E in
theorem calls_focusS {A : M.Adv Srv (Srv.Ans Leak) α} {w : Srv → ℕ} {m} (h₀ : w (.key none) = 0)
    (h' : ∀ j, w (.corrupt j) = 0) (h₁ : ∀ i j t x, w (.start i t x) ≤ w (.start j t x))
    (h : Calls A w m) : Calls (focusS u n A) w m := by
  have c : ∀ q, Calls (srv q : M.Adv Srv (Srv.Ans Leak) _) w (w q) := fun q => Calls.call ..
  refine Cost.mono (cost_opening (c := srv) (a := 0) (m := m) ((c _).mono h₀.le)
    (fun j => (c _).mono (h' j).le) fun _ _ => ?_) (by simp)
  exact (Calls.wrap (cost_focusSrv (fun q _ _ => c q) h₁ _ _) h _).map _

omit X L E in
theorem focusS_bound {A : M.Adv Srv (Srv.Ans Leak) α} {qH qK qU qE qF qV qS qN}
    (h : SrvBound A qH qK qU qE qF qV qS qN) : SrvBound (focusS u n A) qH u qU qE qF qV qS qN := by
  have k : ∀ {w : Srv → ℕ} {m}, w (.key none) = 0 → (∀ j, w (.corrupt j) = 0) →
      (∀ i j t x, w (.start i t x) = w (.start j t x)) → Calls A w m → Calls (focusS u n A) w m :=
    fun a b c => calls_focusS a b fun _ _ _ _ => (c ..).le
  refine ⟨?_, ?_, k rfl ?_ ?_ h.upkeep, k rfl ?_ ?_ h.eval, k rfl ?_ ?_ h.value,
    k rfl ?_ ?_ h.check, k rfl ?_ ?_ h.session, k rfl ?_ ?_ h.finish⟩
  · exact (cost_opening (c := srv) (a := 0) (Cost.ask _) (fun _ => Cost.ask _) fun _ _ =>
      (Hashes.wrap (w := fun _ => 0) (cost_focusSrv (fun _ _ _ => Cost.ask _)
      (fun _ _ _ _ => le_rfl) _ _) h.hash (Calls.zero A) _).map _).mono (by simp)
  · refine (cost_opening (c := srv) (a := 1) (Cost.ask _) (fun _ => Cost.ask _) fun _ _ =>
      (Calls.wrap (w := fun _ => 0) (cost_focusSrv ?_ (fun _ _ _ _ => le_rfl) _ _) (Calls.zero A)
      _).map _).mono (by simp)
    rintro (_ | _ | _ | _ | _ | _ | _ | _ | _) a - <;>
      first | exact Cost.ask _ | exact absurd rfl (a _)
  all_goals intros; rfl

variable {A : M.Adv Srv (Srv.Ans Leak) Forgery}

omit X L E in
theorem omu_focusS_bound {qH qK qU qE qF qV qS qN} (h : SrvBound A qH qK qU qE qF qV qS qN) :
    SrvBound (S.omu (focusS u n A)) qH u qU qE qF (qV + (qE * S.nOut + 1)) qS qN := by
  have b := focusS_bound (u := u) (n := n) h
  exact ⟨S.omu_hashes b.hash, S.omu_calls (fun _ _ _ _ => rfl) b.key,
    S.omu_calls (fun _ _ _ _ => rfl) b.upkeep, S.omu_calls (fun _ _ _ _ => rfl) b.eval,
    S.omu_calls (fun _ _ _ _ => rfl) b.value, S.omu_checks b.check b.eval,
    S.omu_calls (fun _ _ _ _ => rfl) b.session, S.omu_calls (fun _ _ _ _ => rfl) b.finish⟩

variable (S) in
open Classical in
/-- The end of the game `omu`. -/
noncomputable def omuEnd (o : Forgery × Book) : M.Adv Srv (Srv.Ans Leak) Bool :=
  if S.OneMore o.2 o.1 then every (o.1.2.2.map fun io =>
    Prod.snd <$> call (RG := Srv.Ans Leak) (.check o.1.1 o.1.2.1 io.1 io.2)) else pure false

omit X L E in
theorem omu_focusS : S.omu (focusS u n A) = opening srv u n fun made secs =>
    wrap S.noted (Prod.fst <$> wrap (focusSrv srv u made secs) A {}) (openBook u n) >>= S.omuEnd := by
  rw [omu, focusS]
  erw [wrap_opening (S := S) id fun q b => wrap_call ..]
  simp only [opening, bind_assoc]
  rfl

end Omu

end Sylvanite.Final.Scheme
