import MoulinMajority.Sealed.OnBytes.Proof.TablesBase
/-! # Hidden names for any type of handles, numbered at their first use -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Many
open Classical Function Common.Hop MoulinMajority.Linking.Guess MoulinMajority.Sessions
open Common hiding put put_self put_ne
open scoped ENNReal
variable {N K X Z Q α σ : Type} {Y : X → Type} {V : Z → Type} {R : Q → Type}

/-- A call of the oracle at a name and a rest, and one at the hidden name of a handle. -/
inductive Ask (N K X : Type) | ask (n : N) (x : X) | eval (k : K) (x : X)
abbrev Ask.Ans (Y : X → Type) : Ask N K X → Type | .ask _ x => Y x | .eval _ x => Y x
abbrev Up (N K : Type) (Y : X → Type) (V : Z → Type) := Two (Ask.Ans (N := N) (K := K) Y) V
abbrev Low (N K : Type) (Y : X → Type) (V : Z → Type) := Two (Hop.Keyed.Cell.Ans (N := N) (H := K) Y) V
abbrev Box (N : Type) (m : ℕ) (Y : X → Type) (V : Z → Type) := Two V (Hop.Keyed.Cell.Ans (N := N) (H := Fin m) Y)
def isEval : Ask N K X ⊕ Z → Bool | .inl (.eval ..) => true | _ => false
def isAsk : Ask N K X ⊕ Z → Bool | .inl (.ask ..) => true | _ => false
def low (late : Bool) : (c : Ask N K X ⊕ Z) → Prog _ (Low N K Y V) (Up N K Y V c)
  | .inl (.ask n x) => .ask (.inl (.base n x)) .ret
  | .inl (.eval k x) => if late then .ask (.inl (.own k x)) .ret else .ask (.inl (.name k)) fun n => .ask (.inl (.base n x)) .ret
  | .inr z => .ask (.inr z) .ret
def grown (d : List K) (k : K) : List K := if k ∈ d then d else d ++ [k]
abbrev all {m} : Fin m → X → Prop := fun _ _ => True
variable (m : ℕ) (junk : (x : X) → Y x)
def step : (c : Ask N K X ⊕ Z) → List K → Prog (Hop.Keyed.Call N (all (m := m) (X := X)) ⊕ Z) (Two (Hop.Keyed.Call.Reply Y all) V) (Up N K Y V c × List K)
  | .inl (.ask n x), d => .ask (.inl (.ask n x)) fun y => .ret (y, d)
  | .inl (.eval k x), d => if h : (grown d k).idxOf k < m then .ask (.inl (.eval ⟨_, h⟩ x trivial)) fun y => .ret (y, grown d k)
      else .ret (junk x, grown d k)
  | .inr z, d => .ask (.inr z) fun y => .ret (y, d)
def both (late : Bool) : (c : Ask N K X ⊕ Z) → List K → Prog _ (Box N m Y V) (Up N K Y V c × List K)
  | .inl (.ask n x), d => .ask (.inr (.base n x)) fun y => .ret (y, d)
  | .inl (.eval k x), d => if h : (grown d k).idxOf k < m then
        if late then .ask (.inr (.own ⟨_, h⟩ x)) fun y => .ret (y, grown d k)
        else .ask (.inr (.name ⟨_, h⟩)) fun n => .ask (.inr (.base n x)) fun y => .ret (y, grown d k)
      else .ret (junk x, grown d k)
  | .inr z, d => .ask (.inl z) fun y => .ret (y, d)

theorem both_eq {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {T : Tab V} {T' : Tab V'}
    {z : Z} {z' : Z'} (c : V z → V' z') (law : (ν z).map c = ν' z') (same : (T z).map c = T' z') {k : V z → Prog Z V Bool}
    {k' : V' z' → Prog Z' V' Bool} (h : ∀ v, lazy ν (k v) (put T z v) true = lazy ν' (k' (c v)) (put T' z' (c v)) true) :
    lazy ν (.ask z k) T true = lazy ν' (.ask z' k') T' true := by
  rcases u : T z with _ | v
  · rw [u] at same
    rw [lazy_new k u, lazy_new k' same.symm, ← law, avg_map]; exact congrArg _ (funext h)
  · rw [u] at same
    have := h v
    rw [put_same u, put_same same.symm] at this
    rwa [lazy_ask_some k u, lazy_ask_some k' same.symm]

/-- The tables agree, where handle number h stands for the h-th handle used. -/
structure Agree (d : List K) (T : Tab (Low N K Y V)) (T' : Tab (Box N m Y V)) : Prop where
  (side : ∀ z, T (.inr z) = T' (.inl z)) (base : ∀ n x, T (.inl (.base n x)) = T' (.inr (.base n x))) (nodup : d.Nodup)
  name : ∀ (h : Fin m) k, d[h.1]? = some k → T (.inl (.name k)) = T' (.inr (.name h))
  own : ∀ (h : Fin m) k x, d[h.1]? = some k → T (.inl (.own k x)) = T' (.inr (.own h x))
  new : ∀ k ∉ d, T (.inl (.name k)) = none ∧ ∀ x, T (.inl (.own k x)) = none
  new' : ∀ h : Fin m, d.length ≤ h.1 → T' (.inr (.name h)) = none ∧ ∀ x, T' (.inr (.own h x)) = none
variable {m} {d : List K} {T : Tab (Low N K Y V)} {T' : Tab (Box N m Y V)}
theorem Agree.grown (h : Agree m d T T') (k : K) : Agree m (grown d k) T T' := by
  unfold Many.grown; split_ifs with c
  · exact h
  have at' (j : Fin m) (k') (e : (d ++ [k])[j.1]? = some k') : d[j.1]? = some k' ∨ d.length ≤ j.1 ∧ k' ∉ d := by
    rcases lt_or_ge j.1 d.length with u | u
    · exact .inl (by rwa [List.getElem?_append_left u] at e)
    · rw [List.getElem?_append_right u] at e
      obtain rfl : k = k' := by have := List.mem_of_getElem? e; exact (List.mem_singleton.1 this).symm
      exact .inr ⟨u, c⟩
  refine ⟨h.side, h.base, List.nodup_append.2 ⟨h.nodup, List.nodup_singleton _, fun a u b v => by cases List.mem_singleton.1 v; rintro rfl; exact c u⟩,
    fun j k' e => (at' j k' e).elim (h.name j k') fun u => (h.new _ u.2).1.trans (h.new' j u.1).1.symm,
    fun j k' x e => (at' j k' e).elim (h.own j k' x) fun u => ((h.new _ u.2).2 x).trans ((h.new' j u.1).2 x).symm,
    fun k' u => h.new k' fun v => u (List.mem_append_left _ v), fun j u => h.new' j (le_trans (by simp) u)⟩
theorem Agree.inj (h : Agree m d T T') {j j' : Fin m} {k k'} (e : d[j.1]? = some k) (e' : d[j'.1]? = some k') : k' = k ↔ j' = j := by
  refine ⟨fun u => Fin.ext ?_, fun u => by subst u; exact Option.some.inj (e'.symm.trans e)⟩
  subst u
  obtain ⟨l, u⟩ := List.getElem?_eq_some_iff.1 e
  obtain ⟨l', u'⟩ := List.getElem?_eq_some_iff.1 e'
  exact (List.Nodup.getElem_inj_iff h.nodup).1 (u'.trans u.symm)
theorem Agree.putSide (h : Agree m d T T') (z v) : Agree m d (put T (.inr z) v) (put T' (.inl z) v) := by
  refine ⟨fun z' => ?_, fun n x => ?_, h.nodup, fun j k e => ?_, fun j k x e => ?_, fun k u => ?_, fun j u => ?_⟩
  · by_cases c : z' = z
    · cases c; rw [put_self, put_self]
    · rw [put_ne _ _ fun u => c (Sum.inr.inj u), put_ne _ _ fun u => c (Sum.inl.inj u)]; exact h.side z'
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.base n x
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.name j k e
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.own j k x e
  · exact ⟨(put_ne _ _ (by nofun)).trans (h.new k u).1, fun x => (put_ne _ _ (by nofun)).trans ((h.new k u).2 x)⟩
  · exact ⟨(put_ne _ _ (by nofun)).trans (h.new' j u).1, fun x => (put_ne _ _ (by nofun)).trans ((h.new' j u).2 x)⟩
theorem Agree.putBase (h : Agree m d T T') (n x v) : Agree m d (put T (.inl (.base n x)) v) (put T' (.inr (.base n x)) v) := by
  refine ⟨fun z' => ?_, fun n' x' => ?_, h.nodup, fun j k e => ?_, fun j k x e => ?_, fun k u => ?_, fun j u => ?_⟩
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.side z'
  · by_cases c : (n', x') = (n, x)
    · cases c; rw [put_self, put_self]
    · rw [put_ne _ _ fun u => c (by cases u; rfl), put_ne _ _ fun u => c (by cases u; rfl)]; exact h.base n' x'
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.name j k e
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.own j k x e
  · exact ⟨(put_ne _ _ (by nofun)).trans (h.new k u).1, fun x => (put_ne _ _ (by nofun)).trans ((h.new k u).2 x)⟩
  · exact ⟨(put_ne _ _ (by nofun)).trans (h.new' j u).1, fun x => (put_ne _ _ (by nofun)).trans ((h.new' j u).2 x)⟩
theorem Agree.putName (h : Agree m d T T') {j : Fin m} {k} (e : d[j.1]? = some k) (v) :
    Agree m d (put T (.inl (.name k)) v) (put T' (.inr (.name j)) v) := by
  have mk := List.mem_of_getElem? e
  have lt := (List.getElem?_eq_some_iff.1 e).1
  refine ⟨fun z' => ?_, fun n x => ?_, h.nodup, fun j' k' e' => ?_, fun j k x e => ?_, fun k' u => ?_, fun j' u => ?_⟩
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.side z'
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.base n x
  · by_cases c : k' = k
    · cases (h.inj e e').1 c; cases c; rw [put_self, put_self]
    · rw [put_ne _ _ fun u => c (by cases u; rfl), put_ne _ _ fun u => c ((h.inj e e').2 (by cases u; rfl))]; exact h.name j' k' e'
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.own j k x e
  · exact ⟨(put_ne _ _ fun w => u (by cases w; exact mk)).trans (h.new k' u).1, fun x => (put_ne _ _ (by nofun)).trans ((h.new k' u).2 x)⟩
  · exact ⟨(put_ne _ _ fun w => by cases w; omega).trans (h.new' j' u).1, fun x => (put_ne _ _ (by nofun)).trans ((h.new' j' u).2 x)⟩
theorem Agree.putOwn (h : Agree m d T T') {j : Fin m} {k} (e : d[j.1]? = some k) (x v) :
    Agree m d (put T (.inl (.own k x)) v) (put T' (.inr (.own j x)) v) := by
  have mk := List.mem_of_getElem? e
  have lt := (List.getElem?_eq_some_iff.1 e).1
  refine ⟨fun z' => ?_, fun n x => ?_, h.nodup, fun j k e => ?_, fun j' k' x' e' => ?_, fun k' u => ?_, fun j' u => ?_⟩
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.side z'
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.base n x
  · rw [put_ne _ _ (by nofun), put_ne _ _ (by nofun)]; exact h.name j k e
  · by_cases c : (k', x') = (k, x)
    · cases (h.inj e e').1 (congrArg Prod.fst c); cases c; rw [put_self, put_self]
    · rw [put_ne _ _ fun u => c (by cases u; rfl), put_ne _ _ fun u => c (by cases u; rw [(h.inj e e').2 rfl])]; exact h.own j' k' x' e'
  · exact ⟨(put_ne _ _ (by nofun)).trans (h.new k' u).1, fun x => (put_ne _ _ fun w => u (by cases w; exact mk)).trans ((h.new k' u).2 x)⟩
  · exact ⟨(put_ne _ _ (by nofun)).trans (h.new' j' u).1, fun x => (put_ne _ _ fun w => by cases w; omega).trans ((h.new' j' u).2 x)⟩
theorem grown_at (d : List K) (k : K) : (grown d k)[(grown d k).idxOf k]? = some k ∧ (grown d k).idxOf k < (grown d k).length ∧
    (grown d k).length ≤ d.length + 1 := by
  have mem : k ∈ grown d k := by unfold grown; split_ifs with c; exacts [c, by simp]
  have lt := List.idxOf_lt_length_iff.2 mem
  refine ⟨by rw [List.getElem?_eq_getElem lt, List.getElem_idxOf], lt, ?_⟩
  unfold grown; split_ifs <;> simp

variable [Fintype N] [Nonempty N] (ν : (x : X) → PMF (Y x)) (μ : (z : Z) → PMF (V z))
abbrev lowLaw : (c : Hop.Keyed.Cell N K X ⊕ Z) → PMF (Low N K Y V c) := laws (Hop.Keyed.Cell.law ν) μ
abbrev boxLaw (m : ℕ) : (c : Z ⊕ Hop.Keyed.Cell N (Fin m) X) → PMF (Box N m Y V c) := laws μ (Hop.Keyed.Cell.law ν)
theorem numbered (late : Bool) (p : Prog _ (Up N K Y V) Bool) : ∀ n d (T : Tab (Low N K Y V)) (T' : Tab (Box N m Y V)), Law.Calls isEval p n →
    d.length + n ≤ m → Agree m d T T' → lazy (lowLaw ν μ) (p.via (low late)) T true =
      lazy (boxLaw ν μ m) (p.serve (both m junk late) d >>= fun r => pure r.1) T' true := by
  induction p with
  | ret a => intros; rfl
  | draw q k ih =>
    intro n d T T' c l A
    refine (lazy_drawn q _ T).trans (Eq.trans ?_ (lazy_drawn q _ T').symm)
    exact le_antisymm (avg_le_avg fun b hb => (ih b n d T T' (c b hb) l A).le) (avg_le_avg fun b hb => (ih b n d T T' (c b hb) l A).ge)
  | ask x k ih =>
    intro n d T T' c l A
    rcases x with (⟨a, x⟩ | ⟨a, x⟩) | z
    · exact both_eq (ν := lowLaw (N := N) (K := K) ν μ) (ν' := boxLaw (N := N) ν μ m) (z := .inl (.base a x)) (z' := .inr (.base a x)) (fun v => v) (PMF.map_id _)
        (Option.map_id'.trans (A.base a x)) fun v => ih v n d _ _ (c.2 v) l (A.putBase a x v)
    · obtain ⟨e, lt, le⟩ := grown_at d a
      have n1 : 1 ≤ n := c.1
      have h : (grown d a).idxOf a < m := by omega
      have A' := A.grown a
      have next (v T T') (u : Agree m (grown d a) T T') := ih v (n - 1) (grown d a) T T' (c.2 v) (by omega) u
      show lazy _ ((low late (.inl (.eval a x))).bind _) T true = lazy _ (((both m junk late (.inl (.eval a x)) d).bind _).bind _) T' true
      rw [low, both, dif_pos h]
      cases late
      · exact both_eq (ν := lowLaw (N := N) (K := K) ν μ) (ν' := boxLaw (N := N) ν μ m) (z := .inl (.name a)) (z' := .inr (.name ⟨_, h⟩)) (fun v => v) (PMF.map_id _)
          (Option.map_id'.trans (A'.name ⟨_, h⟩ a e)) fun w =>
          both_eq (ν := lowLaw (N := N) (K := K) ν μ) (ν' := boxLaw (N := N) ν μ m) (z := .inl (.base w x)) (z' := .inr (.base w x)) (fun v => v) (PMF.map_id _)
            (Option.map_id'.trans ((A'.putName (j := ⟨_, h⟩) e w).base w x)) fun v => next v _ _ ((A'.putName (j := ⟨_, h⟩) e w).putBase w x v)
      · exact both_eq (ν := lowLaw (N := N) (K := K) ν μ) (ν' := boxLaw (N := N) ν μ m) (z := .inl (.own a x)) (z' := .inr (.own ⟨_, h⟩ x)) (fun v => v) (PMF.map_id _)
          (Option.map_id'.trans (A'.own ⟨_, h⟩ a x e)) fun v => next v _ _ (A'.putOwn (j := ⟨_, h⟩) e x v)
    · exact both_eq (ν := lowLaw (N := N) (K := K) ν μ) (ν' := boxLaw (N := N) ν μ m) (z := .inr z) (z' := .inl z) (fun v => v) (PMF.map_id _)
        (Option.map_id'.trans (A.side z)) fun v => ih v n d _ _ (c.2 v) l (A.putSide z v)

/-! ## The layer into the box -/
variable (m) (r : (q : Q) → Prog _ (Up N K Y V) (R q))
def numbering : Common.Layer Unit R Bool Unit (Hop.Keyed.Call.Reply (N := N) Y (all (m := m))) Bool where
  σ := List K
  Z := Z
  V := V
  ν := μ
  first _ := pure ((), [])
  host q d := (r q).serve (step m junk) d
  last b _ := pure b
theorem serve_twice {Q₁ Q₂ Q₃ τ : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {R₃ : Q₃ → Type} {h : (x : Q₁) → σ → Prog Q₂ R₂ (R₁ x × σ)}
    {H : (y : Q₂) → τ → Prog Q₃ R₃ (R₂ y × τ)} {h' : (x : Q₁) → σ → Prog Q₃ R₃ (R₁ x × σ)} {t : τ}
    (e : ∀ x s, (h x s).serve H t = (·, t) <$> h' x s) (p : Prog Q₁ R₁ α) (s : σ) : (p.serve h s).serve H t = (·, t) <$> p.serve h' s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih =>
    refine (Law.serve_bind ..).trans ?_
    show (h x s).serve H t >>= _ = _ <$> (h' x s >>= _)
    rw [e, bind_map_left, _root_.map_bind]; exact congrArg _ (funext fun y => ih y.1 y.2)
theorem serve_of_via {Q₁ Q₂ Q₃ : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {R₃ : Q₃ → Type} (g : (x : Q₁) → Prog Q₂ R₂ (R₁ x))
    (h : (y : Q₂) → σ → Prog Q₃ R₃ (R₂ y × σ)) (p : Prog Q₁ R₁ α) (s : σ) : (p.via g).serve h s = p.serve (fun x s => (g x).serve h s) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih => exact (Law.serve_bind ..).trans (congrArg _ (funext fun y => ih y.1 y.2))
theorem box_eq {τ : Type} (t : τ) (h) (late : Bool) (e : ∀ c d, (step (K := K) m junk c d).serve (Hop.under V h) t = (·, t) <$> both m junk late c d)
    (B : Caller R) : (Hop.box (V := Hop.Keyed.Cell.Ans Y) (Hop.Keyed.Cell.law ν) t h fun _ => True).chance ((numbering m junk μ r).run B) =
      (lazy (boxLaw ν μ m) (((B ()).via r).serve (both m junk late) [] >>= fun y => pure y.1) (fun _ => none) true).toReal := by
  rw [Hop.box, comp_on, chance_on]
  refine congrArg (fun p => (lazy (boxLaw ν μ m) p (fun _ => none) true).toReal) ?_
  have := serve_nest (numbering m junk μ r).host (Hop.under V h) (B ()) [] t
  erw [← serve_of_via r (step m junk) (B ()) [], serve_twice e] at this
  have u := congrArg (· >>= fun y => (pure y.1.1 : Prog _ (Box N m Y V) Bool)) this
  refine Eq.trans ?_ (u.symm.trans (bind_map_left ..))
  erw [bind_map_left]; simp only [decide_true, Bool.and_true]; rfl
/-- Names are hidden if at most m calls read under them. Marked calls make one call, and the others never call the oracle at a name. -/
theorem hidden [∀ x, Countable (Y x)] (o : Q → Bool) (marked : ∀ q, o q → ∃ c, ∃ f : Up N K Y V c → R q, r q = .ask c (fun y => .ret (f y)) ∧ ¬ isEval c)
    (quiet : ∀ q, ¬ o q → Law.Calls isAsk (r q) 0) (B : Caller R) (v : Gains) (hv : v.Bounds o B) (h : Law.Calls isEval ((B ()).via r) m) :
    Near (lazy (lowLaw ν μ) (((B ()).via r).via (low false)) (fun _ => none) true).toReal
      (lazy (lowLaw ν μ) (((B ()).via r).via (low true)) (fun _ => none) true).toReal (v.hideX 1 0 (m / Fintype.card N))
      (v.hideE 1 0 (m / Fintype.card N) + m ^ 2 / (2 * Fintype.card N)) := by
  let junk (x : X) : Y x := (ν x).support_nonempty.some
  let o' : Hop.Keyed.Call N (all (m := m) (X := X)) → Bool := (· matches .ask ..)
  have start : Agree (N := N) (K := K) (Y := Y) (V := V) m [] (fun _ => none) fun _ => none :=
    ⟨fun _ => rfl, fun _ _ => rfl, List.nodup_nil, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩
  have prof : (numbering m junk μ r).Profile o o' (max · 1) := fun q d u => by
    obtain ⟨c, f, e, n⟩ := marked q u
    rcases c with (⟨a, x⟩ | ⟨a, x⟩) | z
    · exact ⟨.ask (.inl (.ask a x)) fun y => .ret (f y), by simp only [numbering, e]; rfl, fun k => And.intro rfl ⟨le_max_left .., fun _ => trivial⟩⟩
    · exact absurd rfl n
    · exact ⟨.ask (.inr z) fun y => .ret (f y), by simp only [numbering, e]; rfl, fun k => And.intro (le_max_right ..) fun _ => trivial⟩
  have calm {β : Type} (p : Prog _ (Up N K Y V) β) (c : Law.Calls isAsk p 0) (d) : Upto (onBelow o') (p.serve (step m junk) d) 0 := by
    induction p generalizing d with
    | ret a => exact .ret _
    | draw q k ih => exact ⟨fun b u => (ih b (c b u) d).1⟩
    | ask x k ih =>
      refine Upto.then (p := step m junk x d) ?_ fun y => ih y.1 (Law.calls_mono (c.2 y.1) (Nat.sub_le ..)) y.2
      rcases x with (⟨a, x⟩ | ⟨a, x⟩) | z
      · exact absurd c.1 (Nat.not_succ_le_zero 0)
      · simp only [step]; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, .ret _]
      · exact ⟨le_rfl, fun _ => trivial⟩
  have gains := (tools.passes _ _ _ _ _ _ _ _ (numbering m junk μ r) o o' _ prof).1 ⟨[]⟩ B v 0
    (own_of_cost _ o _ (fun _ => 0) (fun _ => false) (fun _ => .ret _) (fun q d u _ => calm _ (quiet q u) d) (fun _ _ => .ret _) B 0
      (fun _ => weighs_zero _) fun _ => Sessions.calls_none _) hv
  have k := tools.keyed N (Fin m) X Y all ν m ((numbering m junk μ r).run B) (v.under (max · 1) 0)
    (fun x => (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)) (by convert gains using 2; rename_i x; cases x <;> rfl)
  simp only [Gains.under, max_self, mul_zero, add_zero, Fintype.card_fin] at k
  rw [numbered junk ν μ false _ m [] _ _ h (by simp) start, numbered junk ν μ true _ m [] _ _ h (by simp) start]
  rw [Hop.Keyed.early, Hop.Keyed.late, box_eq m junk ν μ r _ _ false, box_eq m junk ν μ r _ _ true] at k
  · exact k
  all_goals
    rintro ((⟨a, x⟩ | ⟨a, x⟩) | z) d
    · rfl
    · simp only [step, both]; split_ifs <;> first | rfl | contradiction
    · rfl
end MoulinMajority.Sealed.OnBytes.Many
