import Frm.LssMain
import Frm.AdV
namespace Frm.Lss
open Skel Skel.Prog Skel.Dist Comp Classical

section runs
variable {Q Z H B A C A' C' σ α : Type}
def Only (ok : Q → Prop) : Prog Q Z α → Prop
  | .ret _ => True
  | .ask q k => ok q ∧ ∀ a, Only ok (k a)
  | .coin _ k => ∀ b, Only ok (k b)
theorem only_all (P : Prog Q Z α) {ok : Q → Prop} (h : ∀ q, ok q) : Only ok P := by
  induction P with
  | ret x => trivial
  | ask q k ih => exact ⟨h q, ih⟩
  | coin d k ih => exact ih
def Keeps (st : Step σ Q Z) (J : σ → Prop) (ok : Q → Prop) : Prop :=
  ∀ s q (f : Z × σ → Rat), J s → ok q → (∀ a t, J t → f (a, t) ≤ 0) → (st s q).E f ≤ 0
theorem Keeps.run {st : Step σ Q Z} {J ok} (h : Keeps st J ok) {P : Prog Q Z α} (hP : Only ok P) :
    ∀ s (f : α × σ → Rat), J s → (∀ a t, J t → f (a, t) ≤ 0) → (P.run st s).E f ≤ 0 := by
  induction P with
  | ret x => intro s f j hf; rw [E_ret]; exact hf _ _ j
  | ask q k ih => intro s f j hf; rw [E_ask]; exact h s q _ j hP.1 fun a t j => ih a (hP.2 a) t f j hf
  | coin d k ih => intro s f j hf; rw [E_coin]; exact E_le_const _ Rat.le_refl fun b _ => ih b (hP b) s f j hf
/-- The calls l in turn. -/
def calls : List Q → Prog Q Z Unit
  | [] => .ret ()
  | q :: l => .ask q fun _ => calls l
theorem only_calls {ok : Q → Prop} : ∀ {l : List Q}, (∀ q ∈ l, ok q) → Only ok (calls (Z := Z) l)
  | [], _ => trivial
  | q :: _, h => ⟨h q List.mem_cons_self, fun _ => only_calls fun x m => h x (List.mem_cons_of_mem _ m)⟩
theorem calls_each {ι : Type} {st : Step σ Q Z} (J : σ → Prop) (done : σ → ι → Prop) (q : ι → Q) (l : List ι)
    (h : ∀ s, ∀ j ∈ l, J s → ∃ a s', J s' ∧ done s' j ∧ (∀ k, done s k → done s' k) ∧ ∀ G, (st s (q j)).E G = G (a, s')) :
    ∀ s, J s → ∃ s', J s' ∧ (∀ j ∈ l, done s' j) ∧ (∀ k, done s k → done s' k) ∧ ∀ G, ((calls (l.map q)).run st s).E G = G ((), s') := by
  induction l with
  | nil => exact fun s j => ⟨s, j, nofun, fun _ x => x, fun G => E_ret _ _ _ _⟩
  | cons i l ih =>
    intro s j
    obtain ⟨a, t, a1, a2, a3, a4⟩ := h s i List.mem_cons_self j
    obtain ⟨u, b1, b2, b3, b4⟩ := ih (fun s j m => h s j (List.mem_cons_of_mem _ m)) t a1
    exact ⟨u, b1, fun k m => (List.mem_cons.1 m).elim (fun e => e ▸ b3 _ a2) (b2 k), fun k x => b3 k (a3 k x),
      fun G => by simp only [List.map_cons, calls, E_ask, a4, b4]⟩
theorem calls_try {ι : Type} {st : Step σ Q Z} (J : Nat → σ → Prop) (hit : σ → Prop) (q : ι → Q) (good : ι → Prop)
    (h : ∀ m s a, J (m + 1) s → ∃ b s', J m s' ∧ (hit s ∨ good a → hit s') ∧ ∀ G, (st s (q a)).E G = G (b, s')) (l : List ι) :
    ∀ m s, l.length ≤ m → J m s → (hit s ∨ ∃ a ∈ l, good a) → ∃ s', hit s' ∧ ∀ G, ((calls (l.map q)).run st s).E G = G ((), s') := by
  induction l with
  | nil => exact fun m s _ _ x => ⟨s, x.resolve_right nofun, fun G => E_ret _ _ _ _⟩
  | cons a l ih =>
    intro m s hm j x
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by simp at hm; omega⟩
    obtain ⟨b, t, a1, a2, a3⟩ := h m s a j
    obtain ⟨u, b1, b2⟩ := ih m t (by simp at hm; omega) a1 (by
      rcases x with x | ⟨y, hy, x⟩
      · exact .inl (a2 (.inl x))
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact .inl (a2 (.inr x))
        · exact .inr ⟨y, hy, x⟩)
    exact ⟨u, b1, fun G => by simp only [List.map_cons, calls, E_ask, a3, b2]⟩
/-- Run P, make the honest call q and test its answer. -/
def thenTest (P : Prog (H ⊕ A) (B ⊕ C) α) (q : H) (t : B → Bool) : Prog (H ⊕ A) (B ⊕ C) Bool :=
  P.bind fun _ => .ask (.inl q) fun a => .ret (match a with | .inl b => t b | .inr _ => false)
theorem win_le {δ : Rat} {R : Res H B A' C'} {τ : Simu A' C' A C} {I : Res H B A C} (h : Realizes δ R τ I) (J : I.σ → Prop)
    (ok : H → Prop) (init : ∀ s, I.init.Supp s → J s) (hh : Keeps I.hon J ok) (ha : Keeps I.adv J fun _ => True)
    {P : Prog (H ⊕ A') (B ⊕ C') α} (hP : Only (Sum.elim ok fun _ => True) P) {q t}
    (fin : ∀ s, J s → (I.hon s q).E (fun r => ind (t r.1)) ≤ 0) : ((thenTest P q t).out R.sys).E ind ≤ δ := by
  have k := h Bool (thenTest P q t) ind fun b => ⟨ind_nonneg b, ind_le_one b⟩
  have st : Keeps (τ.on I).sys.step (fun s => J s.2) (Sum.elim ok fun _ => True) := fun s c f j o hf => by
    cases c with
    | inl c => simp only [E_map]; exact hh _ _ _ j o fun a t j => hf _ _ j
    | inr c =>
      simp only [E_map, wrap]
      exact ha.run (only_all _ fun _ => trivial) _ _ j fun a t j => hf _ _ j
  have z : ((thenTest P q t).out (τ.on I).sys).E ind ≤ 0 := by
    rw [E_out]
    refine E_le_const _ Rat.le_refl fun s hs => ?_
    obtain ⟨y, hy, rfl⟩ := supp_map hs
    rw [thenTest, E_run_bind]
    refine st.run hP _ _ (init y hy) fun _ t j => ?_
    simp only [E_ask, E_map, E_ret]; exact fin _ j
  grind
end runs

variable {Pt Pb L X O σ : Type}
/-- Each read gives the value x. -/
def const (Pt : Type) (x : X) : Src Pt Unit X Empty Empty :=
  ⟨Unit, .pure (), fun _ _ => .pure (some ((), x), ()), fun _ e => e.elim⟩
def Good (z : Nat → X) (c : Cache Pb X) : Prop := ∀ g y, c g = some y → y.2 = z g
theorem Good.keep {z : Nat → X} {c : Cache Pb X} (h : Good z c) (g : Nat) (p : Pb) : Good z (c.keep g (p, z g)) := fun a y e => by
  unfold Cache.keep at e
  split at e
  · exact h a y e
  · by_cases x : a = g
    · subst x; rw [put_self] at e; cases e; rfl
    · rw [put_ne _ _ x] at e; exact h a y e
theorem Good.val {z : Nat → X} {c : Cache Pb X} (h : Good z c) (x0 : X) {g : Nat} (s : (c g).isSome) : c.val x0 g = z g := by
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 s
  simp only [Cache.val, e, Option.map_some, Option.getD_some, h g y e]
theorem Good.all {x : X} {c : Cache Pb X} (h : Good (fun _ => x) c) : c.val x = fun _ => x := funext fun g => by
  cases e : c g with
  | none => simp only [Cache.val, e, Option.map_none, Option.getD_none]
  | some y => exact h.val x (by rw [e]; rfl)
/-- On states in J, a read of record g by the party i gives z g. -/
def Gives (st : SS σ Pt Pb X) (J : σ → Prop) (i : Pt) (z : Nat → X) : Prop :=
  ∀ s g, J s → ∃ p s', J s' ∧ ∀ G, (st s (i, g)).E G = G (some (p, z g), s')
theorem Gives.read1 {st : SS σ Pt Pb X} {J i z} (h : Gives st J i z) {c : Cache Pb X} {s} (j : J s) (g : Nat) :
    ∃ p p' s', J s' ∧ ∀ G, ((read1 c i g).run st s).E G = G ((some p', c.keep g (p, z g)), s') := by
  obtain ⟨p, s', j', e⟩ := h s g j
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (keep_some c g (p, z g))
  exact ⟨p, y.1, s', j', fun G => by simp only [Frm.read1, E_ask, e, E_ret, hy, Option.map_some]⟩
theorem Gives.readAll {st : SS σ Pt Pb X} {J i z} (h : Gives st J i z) (l : List Nat) : ∀ {c : Cache Pb X} {s}, J s → Good z c →
    ∃ c' s', J s' ∧ Good z c' ∧ Ext c c' ∧ (∀ g ∈ l, (c' g).isSome) ∧ ∀ G, ((readAll i l c).run st s).E G = G ((true, c'), s') := by
  induction l with
  | nil => exact fun j g => ⟨_, _, j, g, Ext.refl _, nofun, fun G => E_ret _ _ _ _⟩
  | cons g l ih =>
    intro c s j gd
    obtain ⟨p, p', s', j', e⟩ := h.read1 (c := c) j g
    obtain ⟨c', s'', a1, a2, a3, a4, a5⟩ := ih j' (gd.keep g p)
    refine ⟨c', s'', a1, a2, (keep_ext _ _ _).trans a3, fun x m => ?_, fun G => ?_⟩
    · rcases List.mem_cons.1 m with rfl | m
      · exact a3.some (keep_some _ _ _)
      · exact a4 x m
    · simp only [Frm.readAll, E_run_bind, e, Option.isSome_some, if_true, a5]
theorem const_gives (x : X) (i : Pt) : Gives (const Pt x).hon (fun _ => True) i fun _ => x :=
  fun _ _ _ => ⟨(), (), trivial, fun _ => E_pure _ _⟩

def cH (Pt : Type) (x : X) : SS Unit Pt Unit X := (const Pt x).hon
def cA : Step Unit Empty Empty := fun _ e => e.elim
theorem cH_gives (x : X) (i : Pt) : Gives (cH Pt x) (fun _ => True) i fun _ => x := const_gives x i

theorem box_keeps (B : BoxPar Pt X O) (x : X) (N : BSt Pt Unit L X O → Prop) (ok : BH Pt L X O → Prop)
    (hc : ∀ s c, N s → N { s with c := c }) (hl : ∀ s i r v, N s → ok (.opn i r) → N { s with log := (i, r, v) :: s.log }) :
    Keeps (wrap (bxH (L := L) B) (const Pt x).hon) (fun s => Good (fun _ => x) s.1.c ∧ N s.1) ok := fun ⟨b, s⟩ q f j o hf => by
  cases q with
  | info i g =>
    obtain ⟨p, p', s', -, e⟩ := (const_gives x i).read1 (c := b.c) (s := s) trivial g
    simp only [wrap, bxH_info, E_map, E_run_map, e]; exact hf _ _ ⟨j.1.keep g p, hc _ _ j.2⟩
  | opn i r =>
    obtain ⟨c', s', -, a2, -, -, e⟩ := (const_gives x i).readAll r.G (s := s) trivial j.1
    simp only [wrap, bxH_opn, E_map]
    split
    · simp only [E_run_map, e, if_true]; exact hf _ _ ⟨a2, hl _ _ _ _ (hc _ c' j.2) o⟩
    · rw [E_ret]; exact hf _ _ j
  | get i r => simp only [wrap, bxH_get, E_map, E_ret]; exact hf _ _ j

/-- The answer is a value other than v. -/
noncomputable def isOther (v : O) : BB Pb O → Bool | .val (some w) => decide (w ≠ v) | _ => false
/-- The answer is a value. -/
def isValue : BB Pb O → Bool | .val (some _) => true | _ => false
section
variable {δ : Rat} {A' C' α : Type} {B : BoxPar Pt X O} {R : Res (BH Pt L X O) (BB Unit O) A' C'}
theorem net_keeps {N D : Type} (π : Proto (BH Pt L X O) (BB Unit O) N D (Pt × Nat) (Option (Unit × X))) (J : π.τ → Prop)
    (h : ∀ s q, J s → ∃ a t, π.net s q = .ret (a, t) ∧ J t) (x : X) :
    Keeps (π.on (const Pt x)).adv (fun s => J s.1) fun _ => True := fun ⟨b, s⟩ q f j _ hf => by
  rcases q with q | e
  · obtain ⟨a, t, e, j'⟩ := h b q j
    simp only [wrap, E_map, e, E_ret]; exact hf _ _ j'
  · exact e.elim
theorem box_adv (J : BSt Pt Unit L X O → Prop) (h : ∀ s i r, J s → (∀ j ∈ r.W, B.cor j = false → s.Asked j r) →
    J { s with allowed := (i, r) :: s.allowed }) :
    Keeps ((box (L := L) B).on (const Pt B.x0)).adv (fun s => J s.1) fun _ => True :=
  net_keeps (box B) J (fun s q j => by
    cases q with
    | log => exact ⟨_, _, rfl, j⟩
    | allow i r =>
      by_cases y : s.Asked i r ∧ ∀ j ∈ r.W, B.cor j = false → s.Asked j r
      · exact ⟨_, _, if_pos y, h _ _ _ j y.2⟩
      · exact ⟨_, _, if_neg y, j⟩) _
theorem vbox_adv (J : BSt Pt Unit L X O → Prop) (h : ∀ s i r, J s → (∀ j ∈ r.W, B.cor j = false → s.Asked j r) →
    J { s with allowed := (i, r) :: s.allowed }) :
    Keeps ((Ad.vbox (L := L) B).on (const Pt B.x0)).adv (fun s => J s.1) fun _ => True :=
  net_keeps (Ad.vbox B) J (fun s q j => by
    cases q with
    | log => exact ⟨_, _, rfl, j⟩
    | look r => exact ⟨_, _, rfl, j⟩
    | allow i r =>
      by_cases y : s.Asked i r ∧ Ad.All B.cor s.log r
      · exact ⟨_, _, if_pos y, h _ _ _ j y.2.1⟩
      · exact ⟨_, _, if_neg y, j⟩) _
theorem qbox_adv (quo) (J : BSt Pt Unit L X O → Prop) (h : ∀ s i r, J s → J { s with allowed := (i, r) :: s.allowed }) :
    Keeps ((Late.qbox (L := L) B quo).on (const Pt B.x0)).adv (fun s => J s.1) fun _ => True :=
  net_keeps (Late.qbox B quo) J (fun s q j => by
    cases q with
    | log => exact ⟨_, _, rfl, j⟩
    | allow i r V =>
      by_cases y : Late.Arrives B.cor quo s i r V
      · exact ⟨_, _, if_pos y, h _ _ _ j⟩
      · exact ⟨_, _, if_neg y, j⟩) _
theorem get_true (s : BSt Pt Unit L X O × Unit) (j : Good (fun _ => B.x0) s.1.c ∧ True) (i r) :
    (wrap (bxH B) (const Pt B.x0).hon s (.get i r)).E (fun x => ind (isOther (r.fn fun _ => B.x0) x.1)) ≤ 0 := by
  simp only [wrap, bxH_get, E_map, E_ret, j.1.all]
  split <;> simp [isOther]
def Unasked (j : Pt) (r : Req Pt L X O) (s : BSt Pt Unit L X O) : Prop := ¬ s.Asked j r ∧ ∀ i, (i, r) ∉ s.allowed
theorem get_none {j r} (s : BSt Pt Unit L X O × Unit) (h : Good (fun _ => B.x0) s.1.c ∧ Unasked j r s.1) (i) :
    (wrap (bxH B) (const Pt B.x0).hon s (.get i r)).E (fun x => ind (isValue x.1)) ≤ 0 := by
  simp only [wrap, bxH_get, E_map, E_ret, h.2.2 i, if_false, isValue, ind_false]; exact Rat.le_refl
theorem unasked_hon (j : Pt) (r : Req Pt L X O) : Keeps (wrap (bxH (L := L) B) (const Pt B.x0).hon)
    (fun s => Good (fun _ => B.x0) s.1.c ∧ Unasked j r s.1) (· ≠ .opn j r) :=
  box_keeps B _ _ _ (fun _ _ h => h) fun s i r' v h o => ⟨fun ⟨w, m⟩ => (List.mem_cons.1 m).elim
    (fun e => by cases e; exact o rfl) fun m => h.1 ⟨w, m⟩, h.2⟩
theorem unasked_allow {j : Pt} {r : Req Pt L X O} (m : j ∈ r.W) (c : B.cor j = false) (s : BSt Pt Unit L X O) (i r')
    (h : Good (fun _ => B.x0) s.c ∧ Unasked j r s) (a : ∀ j ∈ r'.W, B.cor j = false → s.Asked j r') :
    Good (fun _ => B.x0) s.c ∧ Unasked j r { s with allowed := (i, r') :: s.allowed } :=
  ⟨h.1, h.2.1, fun i' x => (List.mem_cons.1 x).elim (fun e => by cases e; exact h.2.1 (a j m c)) (h.2.2 i')⟩
theorem start_of {β : Type} {t : β} {s : β × Unit} (h : ((Dist.pure ()).map fun u => (t, u)).Supp s) : s.1 = t := by
  obtain ⟨_, _, rfl⟩ := supp_map h; rfl

/-- **What realizes F_open delivers a false value with probability at most its error.** -/
theorem false_le {τ} (h : Realizes δ R τ ((box B).on (const Pt B.x0))) (P : Prog _ _ α) (i r) :
    ((thenTest P (.get i r) (isOther (r.fn fun _ => B.x0))).out R.sys).E ind ≤ δ :=
  win_le h (fun s => Good (fun _ => B.x0) s.1.c ∧ True) (fun _ => True) (fun s hs => by rw [start_of hs]; exact ⟨nofun, trivial⟩)
    (box_keeps B _ (fun _ => True) _ (fun _ _ h => h) fun _ _ _ _ h _ => h)
    (box_adv (fun s => Good (fun _ => B.x0) s.c ∧ True) fun _ _ _ h _ => h)
    (only_all P fun q => by cases q <;> trivial) fun s j => get_true s j i r
/-- The same for verified sums. -/
theorem false_le_v {τ} (h : Realizes δ R τ ((Ad.vbox B).on (const Pt B.x0))) (P : Prog _ _ α) (i r) :
    ((thenTest P (.get i r) (isOther (r.fn fun _ => B.x0))).out R.sys).E ind ≤ δ :=
  win_le h (fun s => Good (fun _ => B.x0) s.1.c ∧ True) (fun _ => True) (fun s hs => by rw [start_of hs]; exact ⟨nofun, trivial⟩)
    (box_keeps B _ (fun _ => True) _ (fun _ _ h => h) fun _ _ _ _ h _ => h)
    (vbox_adv (fun s => Good (fun _ => B.x0) s.c ∧ True) fun _ _ _ h _ => h)
    (only_all P fun q => by cases q <;> trivial) fun s j => get_true s j i r
/-- The same for delivery by quorums. -/
theorem false_le_q {quo τ} (h : Realizes δ R τ ((Late.qbox B quo).on (const Pt B.x0))) (P : Prog _ _ α) (i r) :
    ((thenTest P (.get i r) (isOther (r.fn fun _ => B.x0))).out R.sys).E ind ≤ δ :=
  win_le h (fun s => Good (fun _ => B.x0) s.1.c ∧ True) (fun _ => True) (fun s hs => by rw [start_of hs]; exact ⟨nofun, trivial⟩)
    (box_keeps B _ (fun _ => True) _ (fun _ _ h => h) fun _ _ _ _ h _ => h)
    (qbox_adv _ (fun s => Good (fun _ => B.x0) s.c ∧ True) fun _ _ _ h => h)
    (only_all P fun q => by cases q <;> trivial) fun s j => get_true s j i r
/-- For verified sums, a value is delivered on a request that an honest member never made with probability at most the error. -/
theorem early_le_v {τ} (h : Realizes δ R τ ((Ad.vbox B).on (const Pt B.x0))) {j r} (m : j ∈ r.W) (c : B.cor j = false)
    {P : Prog _ _ α} (hP : Only (Sum.elim (· ≠ .opn j r) fun _ => True) P) (i) :
    ((thenTest P (.get i r) isValue).out R.sys).E ind ≤ δ :=
  win_le h (fun s => Good (fun _ => B.x0) s.1.c ∧ Unasked j r s.1) _
    (fun s hs => by rw [start_of hs]; exact ⟨nofun, nofun, nofun⟩) (unasked_hon j r) (vbox_adv _ (unasked_allow m c)) hP
    fun s x => get_none s x i
end

end Frm.Lss
