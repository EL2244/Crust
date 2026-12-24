import Gyre.Records.Proof.RelabelTr
/-! # Games 3 and 4 on tables that agree up to the translation -/
noncomputable section
namespace Gyre.Records.Shape
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Act Bounded luck rowsOf program slice)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}

def _root_.Gyre.Records.In.Flat : In p π → Prop | .pad .. | .deal .. | .coin .. => False | _ => True
def Plain : Index p π → Prop | .inl a => (a.elim id id).Flat | .inr _ => False
abbrev Big (p : Setup) (π : Primitives) := Tab (Z := Index p π) Index.Out
variable (g : Whole p π)
abbrev hostG := mixed Index.law Plain g
def LL (c : Tabs p π α) (T : Big p π) : PMF (α × Big p π) := lawWith (hostG g) (c.via fun a => call (R := Index.Out) (.inl a)) T
def RR (c : Sim p π α) (u : Full p π × Big p π) : PMF (α × Full p π × Big p π) :=
  (lawWith (hostG g) (deep c u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
theorem deep_bind (c : Sim p π α) (f : α → Sim p π β) (m : Full p π) : deep (c >>= f) m = deep c m >>= fun y => deep (f y.1) y.2 := by
  show _ <$> (c m.shadow >>= fun y => f y.1 y.2).serve _ _ = _
  simp only [deep, serve_seq, map_bind, bind_map_left]
def logged (s : Shadow p π) : (x : In p π) → x.Out → Shadow p π
  | .kappa k sid i l, y => { s with hashed := s.hashed ++ [(k, sid, i, l, y)] }
  | _, _ => s
variable {g}
theorem LL_pure (a : α) (T) : LL g (pure a) T = .pure (a, T) := rfl
theorem LL_bind (c : Tabs p π α) (f : α → Tabs p π β) (T) : LL g (c >>= f) T = (LL g c T).bind fun r => LL g (f r.1) r.2 := by
  simp only [LL, via_bind, lawWith_seq]
theorem LL_map (c : Tabs p π α) (f : α → β) (T) : LL g (f <$> c) T = (LL g c T).map fun r => (f r.1, r.2) := by
  rw [← bind_pure_comp, LL_bind]; rfl
theorem LL_call (a : In p π ⊕ In p π) (T) : LL g (call (R := Two In.Out In.Out) a) T = hostG g (.inl a) T := by
  simp only [LL, via_call, lawWith_call]
theorem LL_pub (x : In p π) (T) : LL g (pub x) T = hostG g (.inl (.inl x)) T := LL_call (.inl x) T
theorem LL_priv (x : In p π) (T) : LL g (priv x) T = hostG g (.inl (.inr x)) T := LL_call (.inr x) T
theorem host_flat {z : Index p π} (h : Plain z) (T) : hostG g z T = .pure (g z, T) := if_pos h
theorem host_deep {z : Index p π} (h : ¬ Plain z) (T) : hostG g z T = ro Index.law z T := if_neg h
theorem RR_pure (a : α) (u) : RR g (pure a) u = .pure (a, u) := PMF.pure_map ..
theorem RR_bind (c : Sim p π α) (f : α → Sim p π β) (u) : RR g (c >>= f) u = (RR g c u).bind fun r => RR g (f r.1) r.2 := by
  simp only [RR, deep_bind, lawWith_seq, PMF.map_bind, PMF.bind_map]; rfl
theorem RR_map (c : Sim p π α) (f : α → β) (u) : RR g (f <$> c) u = (RR g c u).map fun r => (f r.1, r.2) := by
  rw [← bind_pure_comp, RR_bind]; simp only [RR_pure]; rfl
theorem RR_get (f : Shadow p π → Sim p π β) (u) : RR g (get >>= f) u = RR g (f u.1.shadow) u := rfl
theorem RR_modify (f : Shadow p π → Shadow p π) (u) :
    RR g (modify f : Sim p π Unit) u = .pure ((), { u.1 with shadow := f u.1.shadow }, u.2) := PMF.pure_map ..
theorem RR_sample (l : PMF α) (f : α → Sim p π β) (u) : RR g (StateT.lift (sample l) >>= f) u = l.bind fun a => RR g (f a) u := by
  simp only [RR, ← PMF.map_bind]; rfl
theorem RR_hidden (x : In p π) (u) : RR g (hidden x) u = (hostG g (.inl (.inr x)) u.2).map fun r =>
    (r.1, { u.1 with loose := if x.isPad then x :: u.1.loose else u.1.loose }, r.2) := by
  simp only [RR, deep, hidden, StateT.lift, bind_pure_comp, serve_map, serve_call, Functor.map_map, lawWith_map, lawWith_call,
    PMF.map_comp]; rfl
theorem RR_table (x : In p π) (u) : RR g (table x) u = (hostG g (.inl (.inl x)) u.2).map fun r =>
    (r.1, { u.1 with loose := x :: u.1.loose, shadow := logged u.1.shadow x r.1 }, r.2) := by
  have : RR g (StateT.lift (call (R := Two (fun _ => List Fq) (Two In.Out In.Out)) (.inr (.inl x)))) u =
      (hostG g (.inl (.inl x)) u.2).map fun r => (r.1, { u.1 with loose := x :: u.1.loose }, r.2) := by
    simp only [RR, deep, StateT.lift, bind_pure_comp, serve_map, serve_call, Functor.map_map, lawWith_map, lawWith_call,
      PMF.map_comp]; rfl
  rw [table, RR_bind, this, PMF.bind_map]
  refine congrArg _ (funext fun r => ?_)
  cases x <;> exact PMF.pure_map ..
theorem RR_idealG (b : HashIn p) (u) : RR g (idealG b) u = (ro Index.law (.inr (.inl b)) u.2).map fun r => (r.1, u.1, r.2) := by
  rw [← host_deep (g := g) (z := .inr (.inl b)) id]
  show PMF.map _ (PMF.bind _ fun r => PMF.pure _) = PMF.bind _ _
  rw [PMF.map_bind]
  refine congrArg _ (funext fun r => (PMF.pure_map ..).trans (congrArg PMF.pure (Prod.ext ?_ rfl)))
  funext k; simp only [Ext.read, zero_add, List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp
theorem RR_pad (b : PadIn p) (u) : RR g ((·.getD 0 0) <$> ideal (.pad b)) u = (ro Index.law (.inr (.inr b)) u.2).map fun r => (r.1, u.1, r.2) := by
  rw [← host_deep (g := g) (z := .inr (.inr b)) id]
  show PMF.map _ (PMF.bind _ fun r => PMF.pure _) = PMF.bind _ _
  rw [PMF.map_bind]
  exact congrArg _ (funext fun r => PMF.pure_map ..)
/-- What every run of the simulator's code keeps. -/
theorem RR_leaves {c : Sim p π α} {u P} (h : Leaves P (c u.1.shadow)) : ∀ r ∈ (RR g c u).support,
    P (r.1, r.2.1.shadow) ∧ r.2.1.clash = u.1.clash ∧ ∀ x ∈ u.1.loose, x ∈ r.2.1.loose := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
  refine lawWith_leaves (P := fun w => P w.1 ∧ True ∧ ∀ x ∈ u.1.loose, x ∈ w.2) ?_ _ w hw |>.imp id (.imp (fun _ => rfl) id)
  generalize c u.1.shadow = d at h
  suffices ∀ l, (∀ x ∈ u.1.loose, x ∈ l) → Leaves (fun w => P w.1 ∧ True ∧ ∀ x ∈ u.1.loose, x ∈ w.2) (d.serve _ l) from this _ fun _ => id
  induction d with
  | ret a => exact fun l hl => ⟨h, trivial, hl⟩
  | draw l k ih => exact fun l hl b => ih b (h b) l hl
  | ask x k ih =>
    intro l hl
    rcases x with mv | x | x
    · cases mv <;> first | exact ih _ (h _) l hl | exact fun _ => ih _ (h _) l hl
    · exact fun _ => ih _ (h _) _ fun y hy => List.mem_cons_of_mem _ (hl y hy)
    · exact fun _ => ih _ (h _) _ fun y hy => by split_ifs <;> simp [hl y hy]
theorem RR_gifts {c : Sim p π α} {u} : ∀ r ∈ (RR g c u).support, r.2.1.gifts = u.1.gifts := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨w, -, rfl⟩ := mem_lawWith_map.1 hy
  rfl
def flatO : Ocall p π → Prop | .inr a => (a.elim id id).Flat | .inl _ => False
/-- Code that reads whole tables alone. -/
theorem RR_flat {c : Sim p π α} {u D post} (h : Tri g D c u.1.shadow post) (hf : Path flatO (fun _ _ => True) (fun _ => True) (c u.1.shadow)) :
    ∀ r ∈ (RR g c u).support, post r.1 r.2.1.shadow ∧ r.2.2 = u.2 ∧ r.2.1.clash = u.1.clash ∧ ∀ x ∈ u.1.loose, x ∈ r.2.1.loose := by
  intro r hr
  have b := (RR_leaves (leaves_true _) r hr).2
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
  have h := Path.and h hf
  suffices post w.1.1.1 w.1.1.2 ∧ w.2 = u.2 from ⟨this.1, this.2, b⟩
  clear hr hy b hf
  generalize c u.1.shadow = d at h hw
  generalize u.1.loose = l at hw
  induction d generalizing l with
  | ret a => cases (PMF.mem_support_pure_iff ..).1 hw; exact ⟨h, rfl⟩
  | draw l k ih => obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hw; exact ih b (h b) _ hb
  | ask x k ih =>
    rcases x with mv | x | x
    · exact h.1.elim
    all_goals
      obtain ⟨b, hb, hw⟩ := (PMF.mem_support_bind_iff ..).1 hw
      rw [host_flat (by exact h.1), PMF.mem_support_pure_iff] at hb
      subst hb; exact ih _ (h.2 _ rfl) _ hw
theorem Coupled.of_right {γ : Type} {Rel : α → β → Prop} {a : PMF α} {b : PMF γ} {f : γ → PMF β}
    (h : ∀ u ∈ b.support, Coupled Rel 1 0 a (f u)) : Coupled Rel 1 0 a (b.bind f) := fun F F' h1 h2 => by
  rw [mean_bind, one_mul, add_zero]; exact le_mean _ fun u hu => by simpa using h u hu F F' h1 h2

def padCall (b : PadIn p) : Deep p π Fq := call (R := Index.Out) (.inr (.inr b))
theorem padCall_seq (b : PadIn p) (f : Fq → Deep p π α) (U : Big p π) : lawWith (ro Index.law) (padCall b >>= f) U =
    (ro Index.law (.inr (.inr b)) U).bind fun r => lawWith (ro Index.law) (f r.1) r.2 := rfl
theorem RR_each_pad {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (b : Fin n → PadIn p) (w : Fin n → Fq) (u : Full p π × Big p π) :
    RR g (each n fun c => if P c then (·.getD 0 0) <$> ideal (.pad (b c)) else pure (w c)) u =
      (lawWith (ro Index.law) (each n fun c => if P c then padCall (b c) else pure (w c)) u.2).map
        fun r => (r.1, u.1, r.2) := by
  induction n generalizing u with
  | zero => exact (RR_pure ..).trans (PMF.pure_map (fun r : (Fin 0 → Fq) × Big p π => (r.1, u.1, r.2)) (Fin.elim0, u.2)).symm
  | succ n ih =>
    have h0 : RR g (if P 0 then (·.getD 0 0) <$> ideal (.pad (b 0)) else pure (w 0)) u = (lawWith (ro Index.law)
        (if P 0 then padCall (b 0) else pure (w 0)) u.2).map fun r => (r.1, u.1, r.2) := by
      split
      · rw [RR_pad]; exact congrArg _ (lawWith_call ..).symm
      · exact (RR_pure ..).trans (PMF.pure_map (fun r : Fq × Big p π => (r.1, u.1, r.2)) (w 0, u.2)).symm
    rw [each_succ, each_succ, RR_bind, h0, PMF.bind_map, lawWith_seq, PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    rw [comp, RR_bind, ih (fun c => P c.succ), PMF.bind_map, lawWith_seq, PMF.map_bind]
    exact congrArg _ (funext fun r' => (RR_pure ..).trans (PMF.pure_map (fun r : (Fin (n + 1) → Fq) × Big p π => (r.1, u.1, r.2)) (Fin.cons r.1 r'.1, r'.2)).symm)
theorem big_ne {a x : Index p π} (e : a ≠ x) (U : Big p π) (v) :
    @update _ _ (fun a b => propDecidable (a = b)) U x v a = U a := @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e _ _
theorem fresh_cells {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (b : Fin n → PadIn p) (inj : Injective b) (w : Fin n → Fq) (U : Big p π)
    (hU : ∀ c, P c → U (.inr (.inr (b c))) = none) :
    Coupled (fun s r => (r.1 = fun c => if P c then s c else w c) ∧ (∀ c, P c → r.2 (.inr (.inr (b c))) = some (s c)) ∧
      ∀ z, (∀ c, P c → z ≠ .inr (.inr (b c))) → r.2 z = U z) 1 0 (each n fun _ => unif Fq)
      (lawWith (ro Index.law) (each n fun c => if P c then padCall (b c) else pure (w c)) U) := by
  induction n generalizing U with
  | zero => exact Coupled.pure ⟨Subsingleton.elim _ _, fun i => i.elim0, fun _ _ => rfl⟩
  | succ n ih =>
    have ne (i : Fin n) : (.inr (.inr (b i.succ)) : Index p π) ≠ .inr (.inr (b 0)) :=
      fun h => Fin.succ_ne_zero i (inj (Sum.inr.inj (Sum.inr.inj h)))
    have ih := ih (fun c => P c.succ) (fun c => b c.succ) (fun _ _ h => Fin.succ_injective _ (inj h)) fun c => w c.succ
    rw [each_succ, each_succ]
    by_cases c : P 0
    · rw [if_pos c, padCall_seq, ro_none _ (hU 0 c), PMF.bind_map]
      refine cthen (Coupled.refl (unif Fq)) fun v _ e => ?_
      subst e
      rw [comp, lawWith_seq]
      refine cthen (ih _ fun i k => (big_ne (ne i) ..).trans (hU _ k)) fun s r h => Coupled.pure ⟨?_, ?_, fun z hz => ?_⟩
      · funext i; refine Fin.cases (if_pos c).symm (fun j => ?_) i; exact congrFun h.1 j
      · exact Fin.cases (fun _ => (h.2.2 _ fun i _ => (ne i).symm).trans (by simp)) h.2.1
      · exact (h.2.2 z fun i k => hz i.succ k).trans (big_ne (hz 0 c) ..)
    · rw [if_neg c, pure_bind, lawWith_seq]
      refine cleft fun v _ => cthen (ih _ fun i k => hU _ k) fun s r h => Coupled.pure ⟨?_, ?_, fun z hz => h.2.2 z fun i k => hz i.succ k⟩
      · funext i; refine Fin.cases (if_neg c).symm (fun j => ?_) i; exact congrFun h.1 j
      · exact Fin.cases (fun k => (c k).elim) h.2.1

/-! ## The tables -/
variable (wd : Batch p π → Script p π → ℕ)
def Inside (sid : Batch p π) (V : Script p π) (v : ℕ) (c : Fin (2 ^ 25)) : Prop :=
  start (wd sid V) #V.D v + c.val < start (wd sid V) #V.D (v + 1) ∧ v < #V.D
/-- The entry of game 3 at `a` is made of the entries of game 4. -/
def Agree (T U : Big p π) (a : In p π ⊕ In p π) : HashIn p ⊕ Sid p × View p → Prop
  | .inl b => HEq (T (.inl a)) (U (.inr (.inl b)))
  | .inr b => ∃ k sid V G v i l, a.elim id id = .pad k sid V G v i l ∧ ∃ y w : Long, HEq (T (.inl a)) (some y) ∧ HEq (U (.inl a)) (some w) ∧
      ∀ c, if Inside wd sid V v c then U (.inr (.inr (b.1, b.2, G, start (wd sid V) #V.D v + c.val, i, l))) = some (y c) else y c = w c
variable (g) (keys : ℕ → Party p → Key)
def Tables' (s : Shadow p π) (l : List (In p π)) (T U : Big p π) : Prop := ∃ ρ : In p π ⊕ In p π → Option (HashIn p ⊕ Sid p × View p),
  (∀ a b, ρ a = some b → Trans g keys s a b ∧ Agree wd T U a b) ∧ (∀ c, U (.inr c) ≠ none → ∃ a b, ρ a = some b ∧ Cell wd a b c) ∧
  (∀ a, ρ a = none → T (.inl a) = U (.inl a)) ∧ ∀ a, U (.inl a) ≠ none → a.elim id id ∈ l ∧ (ρ a = none → Stuck g s a)
variable {g keys wd} {s s' : Shadow p π} {l l' : List (In p π)} {T U T' U' : Big p π}
theorem Tables'.widen (h : Tables' g wd keys s l T U) (w : Wider s s') (e : s'.dealer = s.dealer) (hl : ∀ x ∈ l, x ∈ l') :
    Tables' g wd keys s' l' T U :=
  let ⟨ρ, h1, h2, h3, h4⟩ := h
  ⟨ρ, fun a b e => (h1 a b e).imp_left (.wider w), h2, h3, fun a u => (h4 a u).imp (hl _) fun k n => (k n).same w e⟩
theorem Agree.keep {a b} (h : Agree wd T U a b) (e1 : T' (.inl a) = T (.inl a)) (e2 : U' (.inl a) = U (.inl a))
    (e3 : ∀ c, Cell wd a b c → U' (.inr c) = U (.inr c)) : Agree wd T' U' a b := by
  cases b with
  | inl b => show HEq _ _; rw [e1, e3 _ rfl]; exact h
  | inr b =>
    obtain ⟨k, sid, V, G, v, i, l, e, y, w, h1, h2, h3⟩ := h
    refine ⟨k, sid, V, G, v, i, l, e, y, w, e1 ▸ h1, e2 ▸ h2, fun c => ?_⟩
    have := h3 c
    split_ifs at this ⊢ with d
    · rw [e3 _ ⟨k, sid, V, G, v, i, l, e, _, rfl, Nat.le_add_right .., d.1⟩]; exact this
    · exact this
theorem read_same (h : Tables' g wd keys s l T U) {a} (k : Stuck g s a) (hl : ∀ x ∈ l, x ∈ l') (ha : a.elim id id ∈ l') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Tables' g wd keys s l' r.2 r'.2) 1 0 (ro Index.law (.inl a) T) (ro Index.law (.inl a) U) := by
  obtain ⟨ρ, h1, h2, h3, h4⟩ := h
  have n : ρ a = none := by cases e : ρ a; rfl; exact (k.not (h1 _ _ e).1).elim
  cases e : T (.inl a) with
  | some v =>
    rw [ro_some _ e, ro_some _ ((h3 a n).symm.trans e)]
    exact Coupled.pure ⟨rfl, ρ, h1, h2, h3, fun a u => (h4 a u).imp_left (hl _)⟩
  | none =>
    rw [ro_none _ e, ro_none _ ((h3 a n).symm.trans e)]
    refine Coupled.map ((Coupled.refl _).mono ?_ le_rfl le_rfl)
    rintro v _ rfl
    dsimp only
    refine ⟨rfl, ρ, fun a' b c => ⟨(h1 a' b c).1, ?_⟩, fun b c => h2 b (by rwa [big_ne (by simp)] at c), fun a' c => ?_, fun a' c => ?_⟩
    · have ne : (.inl a' : Index p π) ≠ .inl a := by rintro ⟨⟩; simp [n] at c
      exact (h1 a' b c).2.keep (big_ne ne ..) (big_ne ne ..) fun _ _ => big_ne (by simp) ..
    · by_cases e : a' = a
      · subst e; simp
      · rw [big_ne (by simpa using e), big_ne (by simpa using e)]; exact h3 a' c
    · by_cases e : a' = a
      · subst e; exact ⟨ha, fun _ => k⟩
      · exact (h4 a' (by rwa [big_ne (by simpa using e)] at c)).imp_left (hl _)
/-- A read that translates, for the first time. -/
theorem Tables'.move [Countable π.kem.EK] (h : Tables' g wd keys s l T U) (L : Listed g s) (short : s.entries.length < q ^ 16) {a b} (t : Trans g keys s a b)
    (ag : Agree wd T' U' a b) (e1 : ∀ z, z ≠ .inl a → T' z = T z) (e2 : ∀ a', a' ≠ a → U' (.inl a') = U (.inl a'))
    (e3 : ∀ c, ¬ Cell wd a b c → U' (.inr c) = U (.inr c)) (hl : ∀ x ∈ l, x ∈ l') (ha : U' (.inl a) ≠ none → a.elim id id ∈ l') :
    Tables' g wd keys s l' T' U' := by
  obtain ⟨ρ, h1, h2, h3, h4⟩ := h
  refine ⟨update ρ a (some b), fun a' b' c => ?_, fun c hc => ?_, fun a' c => ?_, fun a' c => ?_⟩
  · by_cases e : a' = a
    · subst e; simp only [update_self, Option.some.injEq] at c; subst c; exact ⟨t, ag⟩
    · rw [update_of_ne e] at c
      exact ⟨(h1 a' b' c).1, (h1 a' b' c).2.keep (e1 _ (by simpa using e)) (e2 _ e) fun x hx => e3 x fun k => e ((h1 a' b' c).1.inj L short t hx k)⟩
  · by_cases e : Cell wd a b c
    · exact ⟨a, b, update_self .., e⟩
    · obtain ⟨a', b', k, d⟩ := h2 c (by rwa [e3 c e] at hc)
      exact ⟨a', b', by rw [update_of_ne fun k' => e (by subst k'; exact (h1 _ _ k).1.one t ▸ d)]; exact k, d⟩
  · have e : a' ≠ a := by rintro rfl; simp at c
    rw [update_of_ne e] at c
    rw [e1 _ (by simpa using e), e2 _ e]; exact h3 a' c
  · by_cases e : a' = a
    · subst e; exact ⟨ha c, fun k => by simp at k⟩
    · rw [update_of_ne e]; exact (h4 a' (by rwa [e2 _ e] at c)).imp_left (hl _)
theorem Tables'.cases [Countable π.kem.EK] (h : Tables' g wd keys s l T U) (L : Listed g s) (short : s.entries.length < q ^ 16) {a b} (t : Trans g keys s a b) :
    Agree wd T U a b ∨ T (.inl a) = none ∧ U (.inl a) = none ∧ ∀ c, Cell wd a b c → U (.inr c) = none := by
  obtain ⟨ρ, h1, h2, h3, h4⟩ := h
  cases e : ρ a with
  | some b' => exact .inl (((h1 _ _ e).1.one t) ▸ (h1 _ _ e).2)
  | none =>
    have e1 : U (.inl a) = none := by by_contra c; exact ((h4 a c).2 e).not t
    refine .inr ⟨(h3 a e).trans e1, e1, fun c k => by_contra fun d => ?_⟩
    obtain ⟨a', b', k', d'⟩ := h2 c d
    rw [(h1 _ _ k').1.inj L short t d' k, e] at k'; cases k'
theorem fresh_moved [Countable π.kem.EK] (h : Tables' g wd keys s l T U) (L : Listed g s) (short : s.entries.length < q ^ 16) {a b} (t : Trans g keys s a (.inl b))
    {v v'} (hv : HEq v v') (ty : Index.Out (.inl a : Index p π) = Index.Out (.inr (.inl b) : Index p π)) :
    Tables' g wd keys s l (@update _ _ (fun a b => propDecidable (a = b)) T (.inl a) (some v))
      (@update _ _ (fun a b => propDecidable (a = b)) U (.inr (.inl b)) (some v')) := by
  refine h.move L short t ?_ (fun z e => big_ne e ..) (fun _ _ => big_ne (by simp) ..) (fun c k => big_ne (by simpa [Cell] using k) ..)
    (fun _ => id) fun c => ?_
  · simp only [Agree, update_self]
    revert v v'; generalize Index.Out (.inl a : Index p π) = A at ty; subst ty; rintro _ _ ⟨⟩; rfl
  · obtain ⟨_, -, -, -, h4⟩ := h; exact (h4 a (by rwa [big_ne (by simp)] at c)).1
theorem read_moved [Countable π.kem.EK] (h : Tables' g wd keys s l T U) (L : Listed g s) (short : s.entries.length < q ^ 16) {a b} (t : Trans g keys s a (.inl b))
    (ty : Index.Out (.inl a : Index p π) = Index.Out (.inr (.inl b) : Index p π))
    (law : HEq (Index.law (.inl a : Index p π)) (Index.law (.inr (.inl b) : Index p π))) :
    Coupled (fun r r' => HEq r.1 r'.1 ∧ Tables' g wd keys s l r.2 r'.2) 1 0 (ro Index.law (.inl a) T) (ro Index.law (.inr (.inl b)) U) := by
  have same : HEq (T (.inl a)) (U (.inr (.inl b))) := (h.cases L short t).elim id fun e => by rw [e.1, e.2.2 _ rfl, ty]
  have opt {A B : Type} (e : A = B) {x : Option A} {y : Option B} (h : HEq x y) :
      (x = none ∧ y = none) ∨ ∃ v v', x = some v ∧ y = some v' ∧ HEq v v' := by
    subst e; cases h; cases x; exacts [.inl ⟨rfl, rfl⟩, .inr ⟨_, _, rfl, rfl, .rfl⟩]
  have pm {A B : Type} (e : A = B) {x : PMF A} {y : PMF B} (h : HEq x y) : Coupled (fun a b => HEq a b) 1 0 x y := by
    subst e; cases h; exact (Coupled.refl _).mono (fun _ _ e => e ▸ .rfl) le_rfl le_rfl
  rcases opt ty same with ⟨e1, e2⟩ | ⟨v, v', e1, e2, e3⟩
  · rw [ro_none _ e1, ro_none _ e2]
    exact Coupled.map ((pm ty law).mono (fun v v' hv => ⟨hv, fresh_moved h L short t hv ty⟩) le_rfl le_rfl)
  · rw [ro_some _ e1, ro_some _ e2]; exact Coupled.pure ⟨e3, h⟩
theorem read_block [Countable π.kem.EK] (h : Tables' g wd keys s l T U) (L : Listed g s) (short : s.entries.length < q ^ 16) {a x W k sid V G v i j}
    (t : Trans g keys s a (.inr (x, W))) (e : a.elim id id = .pad k sid V G v i j) (ty : Index.Out (.inl a : Index p π) = Long)
    (hl : ∀ x ∈ l, x ∈ l') (ha : a.elim id id ∈ l') :
    Coupled (fun r r' => cast ty r.1 = r'.1 ∧ Tables' g wd keys s l' r.2 r'.2) 1 0 (ro Index.law (.inl a) T)
      ((ro Index.law (.inl a) U).bind fun w => lawWith (ro Index.law) (each _ fun c : Fin (2 ^ 25) =>
        if start (wd sid V) #V.D v + c.val < start (wd sid V) #V.D (v + 1) ∧ v < #V.D then
          padCall (x, W, G, start (wd sid V) #V.D v + c.val, i, j) else pure (cast ty w.1 c)) w.2) := by
  rcases h.cases L short t with ⟨_, _, _, _, _, _, _, e', y, w, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · cases e.symm.trans e'
    rcases a with a | a <;> cases e
    all_goals
      rw [ro_some _ (eq_of_heq h1), ro_some _ (eq_of_heq h2), PMF.pure_bind, each_det (v := y) fun c => by
        have := h3 c
        split
        · next d => rw [if_pos (show Inside wd sid V v c from d)] at this; exact (lawWith_call ..).trans (ro_some _ this)
        · next d => rw [if_neg (show ¬ Inside wd sid V v c from d)] at this; rw [this]; rfl]
      exact Coupled.pure ⟨rfl, h.widen (.refl _) rfl hl⟩
  · have law : HEq (Index.law (.inl a : Index p π)) (unif Long) := by rcases a with a | a <;> cases e <;> rfl
    rw [ro_none _ h1, ro_none _ h2, PMF.bind_map]
    generalize hν : Index.law (.inl a : Index p π) = ν at law
    have sm {A B : Type} (e : A = B) (y : A) : HEq (some y) (some (cast e y)) := by subst e; rfl
    have key (w y : Index.Out (.inl a : Index p π)) (U' : Big p π)
        (k1 : ∀ c : Fin (2 ^ 25), if Inside wd sid V v c then U' (.inr (.inr (x, W, G, start (wd sid V) #V.D v + c.val, i, j))) = some (cast ty y c)
          else cast ty y c = cast ty w c)
        (k2 : ∀ z, (∀ c : Fin (2 ^ 25), Inside wd sid V v c → z ≠ .inr (.inr (x, W, G, start (wd sid V) #V.D v + c.val, i, j))) →
          U' z = @update _ _ (fun a b => propDecidable (a = b)) U (.inl a) (some w) z) :
        Tables' g wd keys s l' (@update _ _ (fun a b => propDecidable (a = b)) T (.inl a) (some y)) U' := by
      refine h.move L short t ⟨k, sid, V, G, v, i, j, e, cast ty y, cast ty w, ?_, ?_, k1⟩ (fun z e => big_ne e ..)
        (fun a' e => (k2 _ (by simp)).trans (big_ne (by simpa using e) ..)) (fun c d => (k2 _ fun c' d' e' => d ?_).trans (big_ne (by simp) ..))
        hl fun _ => ha
      · simp only [update_self]; exact sm ty y
      · rw [k2 _ (by simp)]; simp only [update_self]; exact sm ty w
      · cases e'; exact ⟨k, sid, V, G, v, i, j, e, _, rfl, Nat.le_add_right .., d'.1⟩
    rcases a with a | a <;> cases e
    all_goals
      cases law
      rw [show PMF.map _ (unif Long) = PMF.map _ ((unif Long).bind _) from congrArg _ (unif_mix fun c : Fin (2 ^ 25) =>
        start (wd sid V) #V.D v + c.val < start (wd sid V) #V.D (v + 1) ∧ v < #V.D), PMF.map_bind]
      refine cthen (Coupled.refl _) fun w _ e => ?_
      subst e
      rw [PMF.map_comp, ← PMF.map_id (comp ..)]
      refine Coupled.map ((fresh_cells _ (fun c : Fin (2 ^ 25) => (x, W, G, start (wd sid V) #V.D v + c.val, i, j))
        (fun a b e => Fin.ext (by simpa using e)) w _ fun c d => (big_ne (by simp) ..).trans
          (h3 _ ⟨_, _, _, _, _, _, _, rfl, _, rfl, Nat.le_add_right .., d.1⟩)).mono ?_ le_rfl le_rfl)
      rintro y r ⟨k1, k2, k3⟩
      refine ⟨k1.symm, key w _ _ (fun c => ?_) k3⟩
      split
      · next d => exact (k2 c d).trans (congrArg some (if_pos d).symm)
      · next d => exact if_neg d
end Gyre.Records.Shape
