import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.TablesBase
/-! # Pair keys and hedges are hidden until a fall -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Thin
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac fill_all puts_off puts_at serve_bind' mean_draw mean_ret)
open MoulinMajority.Sealed (via_mapM)
open MoulinMajority.Sealed.Many (grown both_eq)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Many (runOut Spot Up low lowLaw Ghost Fair)
open scoped ENNReal
variable {G : Setup} {α β : Type}
attribute [local irreducible] pairOf

/-! ## Names drawn at the start -/
section
variable {N K X Z : Type} {Y : X → Type} {V : Z → Type} {may fits : K → X → Prop}
def known (f : K → N) : (c : Spot N K X ⊕ Z) → Prog _ (Many.Low N K Y V) (Many.Low N K Y V c) | .inl (.name k) => .ret (f k) | c => .ask c .ret
theorem lazy_known (ν : (c : Spot N K X ⊕ Z) → PMF (Many.Low N K Y V c)) (f : K → N) (p : Prog _ (Many.Low N K Y V) Bool) :
    ∀ T T' : Tab (Many.Low N K Y V), (∀ c, (∀ k, c ≠ .inl (.name k)) → T c = T' c) → (∀ k, T (.inl (.name k)) = some (f k)) →
      lazy ν p T true = lazy ν (p.via (known f)) T' true := by
  induction p with
  | ret a => intros; rfl
  | draw q k ih => exact fun T T' a b => (lazy_drawn ..).trans ((congrArg _ (funext fun y => ih y T T' a b)).trans (lazy_drawn ..).symm)
  | ask x k ih =>
    intro T T' a b
    have one (n : ∀ k, x ≠ .inl (.name k)) : lazy ν (.ask x k) T true = lazy ν (.ask x fun y => (k y).via (known f)) T' true :=
      both_eq (fun v => v) (PMF.map_id _) (Option.map_id'.trans (a x n)) fun v => ih v _ _ (fun c u => by
        by_cases w : c = x
        · subst w; rw [put_self, put_self]
        · rw [put_ne _ _ w, put_ne _ _ w]; exact a c u) fun k => (put_ne _ _ (n k).symm).trans (b k)
    rcases x with (_ | _ | h | _) | z
    any_goals exact one nofun
    rw [lazy_ask_some k (b h)]; exact ih (f h) T T' a b
theorem show_each (f : K → N) (late : Bool) {n : ℕ} (e : Fin n → K) (s : List (K × N)) :
    ((each n fun i => (.ask (.inl (.show (e i))) .ret : Prog _ (Up N K Y V) N)).serve (low may fits late) s).via (known f) =
      pure (fun i => f (e i), s ++ List.ofFn fun i => (e i, f (e i))) := by
  induction n generalizing s with
  | zero => exact congrArg Prog.ret (Prod.ext (funext fun i => i.elim0) (by simp))
  | succ n ih =>
    show (Prog.serve _ (each n _ >>= _) (s ++ [(e 0, f (e 0))])).via (known f) = _
    rw [serve_bind', Hop.via_bind, ih fun i => e i.succ]
    exact congrArg Prog.ret (Prod.ext (funext fun i => by refine Fin.cases rfl (fun _ => rfl) i) (by simp [List.ofFn_succ]))
def Calm (may : K → X → Prop) : Many.Ask N K X ⊕ Z → Prop | .inl (.eval k x) => may k x | .inl (.peek _) => False | _ => True
theorem fair_calm {d : List K} {m : ℕ} (all : ∀ k, k ∈ d) (l : d.length ≤ m) {p : Prog _ (Up N K Y V) α} (h : Only (Calm may) p) :
    ∀ g : Ghost K, g.d = d ∧ g.dead = [] → Fair may (fun _ _ => True) m p g fun _ g => g.d = d ∧ g.dead = [] := by
  induction p with
  | ret a => exact fun _ u => u
  | draw q k ih => exact fun g u b _ => ih b (h b) g u
  | ask x k ih =>
    have e (k) : grown d k = d := if_pos (all k)
    rintro ⟨_, out, _⟩ ⟨rfl, rfl⟩
    rcases x with (_ | ⟨a, x⟩ | a | _) | z
    · exact ⟨trivial, fun y => ih y (h.2 y) _ ⟨rfl, rfl⟩⟩
    · exact ⟨⟨nofun, (e a).symm ▸ l, h.1, trivial⟩, fun y => ih y (h.2 y) _ ⟨e a, rfl⟩⟩
    · exact ⟨⟨nofun, (e a).symm ▸ l⟩, fun y => ih y (h.2 y) _ ⟨e a, rfl⟩⟩
    · exact h.1.elim
    · exact ⟨trivial, fun y => ih y (h.2 y) _ ⟨rfl, rfl⟩⟩
end

/-! ## The box -/
abbrev Holder (G : Setup) := (Party G × Party G) ⊕ Party G
abbrev Rest (G : Setup) := Keyed G ⊕ Source
abbrev Rest.Ans (G : Setup) : Rest G → Type := Two Keyed.Ans fun _ => Dig
def restLaw (G : Setup) : (x : Rest G) → PMF (Rest.Ans G x) := laws Keyed.law fun _ => unif Dig
def mayRead : Holder G → Rest G → Prop | .inl p, .inl u => p = u.pair | .inr _, .inr _ => True | _, _ => False
def nameOf (κ : Keys G) : Holder G → Dig := Sum.elim κ.1 κ.2
theorem lazy_named (p : Prog _ (Many.Low Dig (Holder G) (Rest.Ans G) (Below G)) Bool) : lazy (lowLaw (restLaw G) (belowLaw G)) p (fun _ => none) true =
    avg (unif (Keys G)) fun κ => lazy (lowLaw (restLaw G) (belowLaw G)) (p.via (known (nameOf κ))) (fun _ => none) true := by
  have inj : Injective fun h : Holder G => (.inl (.name h) : Spot Dig (Holder G) (Rest G) ⊕ At G) := fun _ _ u => by cases u; rfl
  rw [← fill_all (ν := lowLaw (restLaw G) (belowLaw G)) (X := Keys G) (Y := Dig) (m := fun h κ => nameOf κ h) (T := fun _ => none) (l := Finset.univ.toList)
    inj (fun h κ => nameOf κ h) (fun h κ y => h.elim (fun p => (update κ.1 p y, κ.2)) fun i => (κ.1, update κ.2 i y)) (fun _ y => y) (fun _ _ => rfl)
    (fun _ => PMF.map_id _) (fun h _ _ => by cases h <;> simp [nameOf]) (fun h _ _ => by cases h <;> simp [nameOf])
    (fun h h' _ _ u => by cases h <;> cases h' <;> simp_all [nameOf, update_of_ne]) p (Finset.nodup_toList _) fun _ _ => rfl]
  exact congrArg _ (funext fun κ => lazy_known _ _ p _ _ (fun c u => puts_off fun h _ => (u h).symm) fun h => puts_at inj (Finset.mem_toList.2 (Finset.mem_univ h)))
def place₁ : At G → Spot Dig (Holder G) (Rest G) ⊕ At G
  | .inl (.base (.keyed k u)) => .inl (.base k (.inl u))
  | .inl (.base (.draw k s)) => .inl (.base k (.inr s))
  | .inl (.key rid p) => .inl (.own (.inl p) (.inl (.run rid p)))
  | .inl (.echo a b v e) => .inl (.own (.inl (pairOf a b)) (.inl (.echo a b v e)))
  | .inl (.mark l a b v) => .inl (.own (.inl (pairOf a b)) (.inl (.mark l a b v)))
  | .inl (.drawn i s) => .inl (.own (.inr i) (.inr s))
  | z => .inr z
def back₁ : Spot Dig (Holder G) (Rest G) ⊕ At G → Option (At G)
  | .inl (.base k (.inl u)) => some (.inl (.base (.keyed k u)))
  | .inl (.base k (.inr s)) => some (.inl (.base (.draw k s)))
  | .inl (.own _ (.inl u)) => some (.inl (cellOf u))
  | .inl (.own (.inr i) (.inr s)) => some (.inl (.drawn i s))
  | .inl _ => none
  | .inr z => some z
def as₁ : (z : At G) → Many.Low Dig (Holder G) (Rest.Ans G) (Below G) (place₁ z) → Below G z
  | .inl (.base x) => match x with
    | .nonce .. | .secret .. | .hash _ | .keyed .. | .draw .. | .seeds .. | .streams .. | .bindKey .. | .bindSeed .. | .dither .. | .markHash ..
    | .cover .. | .audit .. => fun y => y
  | .inl (.echo ..) | .inl (.mark ..) | .inl (.nonce ..) | .inl (.cover ..) | .inl (.markHash ..) | .inl (.key ..) | .inl (.bindKey ..) | .inl (.streams ..)
  | .inl (.seeds ..) | .inl (.bindSeed ..) | .inl (.dither ..) | .inl (.drawn ..) | .inl (.secret ..) | .inl (.beside ..) | .inr _ => fun y => y
def over₁ (G : Setup) : Kit G (Up Dig (Holder G) (Rest.Ans G) (Below G)) where
  ora z := .ask (.inr (.inr z)) .ret
  meet _
    | .keyed k u => .ask (.inl (.ask k (.inl u))) .ret
    | .draw k s => .ask (.inl (.ask k (.inr s))) .ret
    | x => side (.base x)
  eval _ u := .ask (.inl (.eval (.inl u.pair) (.inl u))) .ret
  drawn _ i s := .ask (.inl (.eval (.inr i) (.inr s))) .ret
  secret _ i s := .ask (.inl (.eval (.inr i) (.inr s))) fun dr => side (.base (.secret dr i (s.1 % 2 ^ 64)))
  nonce _ i s := .ask (.inl (.eval (.inr i) (.inr s))) fun dr => side (.base (.nonce dr i (s.1 % 2 ^ 64)))
  seeds _ i s th := .ask (.inl (.eval (.inr i) (.inr s))) fun dr => do side (.base (.seeds (← side (.base (.secret dr i (s.1 % 2 ^ 64)))) th i))
  ring _ i := do pure (← each G.n fun j => .ask (.inl (.show (.inl (pairOf i j)))) .ret, ← .ask (.inl (.show (.inr i))) .ret)
/-- The names that the fall of i shows. -/
def ringOf (κ : Keys G) (i : Party G) : List (Holder G × Dig) := (List.ofFn fun j => (.inl (pairOf i j), κ.1 (pairOf i j))) ++ [(.inr i, κ.2 i)]
theorem opened_iff {F : List (Party G)} {p : Party G × Party G} : p.1 ≤ p.2 ∧ Opened F p ↔ ∃ i ∈ F, ∃ j, pairOf i j = p := by
  unfold pairOf
  refine ⟨fun ⟨l, u⟩ => u.elim (fun u => ⟨_, u, p.2, by simp [l]⟩) fun u => ⟨_, u, p.1, by simp [l]⟩, ?_⟩
  rintro ⟨i, u, j, rfl⟩
  rcases le_total i j with l | l <;> simp [Opened, l, u]
theorem find_hedge (κ : Keys G) (F : List (Party G)) (P : Party G → Bool) :
    (F.flatMap (ringOf κ)).find? (fun p => p.1.elim (fun _ => false) P) = (F.find? P).map fun i => (.inr i, κ.2 i) := by
  induction F with
  | nil => rfl
  | cons i F ih =>
    rw [List.flatMap_cons, List.find?_append, ih, ringOf, List.find?_append, List.find?_eq_none.2 (by simp [List.mem_ofFn]), List.find?_cons, List.find?_cons]
    dsimp only [Sum.elim_inr]; cases P i <;> rfl
theorem ring_names {κ : Keys G} {F : List (Party G)} {p} (u : p ∈ F.flatMap (ringOf κ)) : p.2 = nameOf κ p.1 := by
  simp only [List.mem_flatMap, ringOf, List.mem_append, List.mem_ofFn, List.mem_singleton] at u
  obtain ⟨i, -, ⟨j, rfl⟩ | rfl⟩ := u <;> rfl
theorem find_congr {A : Type} {l : List A} {P P' : A → Bool} (h : ∀ a ∈ l, P a = P' a) : l.find? P = l.find? P' := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.find?_cons, List.find?_cons, h a (.head _), ih fun b u => h b (.tail _ u)]
theorem keysHidden : Hides (open₀ G) (open₁ G) := fun B v m hv _ hm => by
  have : ∀ x : Rest G, Countable (Rest.Ans G x) := fun x => by rcases x with x | x; cases x; all_goals infer_instance
  have all (k : Holder G) : k ∈ Finset.univ.toList := Finset.mem_toList.2 (Finset.mem_univ k)
  have within {P : Many.Ask Dig (Holder G) (Rest G) ⊕ At G → Prop} (a : ∀ z, P (.inr z)) (b : ∀ k, P (.inl (.show k))) (c : ∀ k x, mayRead k x → P (.inl (.eval k x))) :
      (over₁ G).Within P := ⟨fun _ => ⟨a _, fun _ => trivial⟩, fun _ _ => ⟨c _ _ rfl, fun _ => trivial⟩, fun _ _ _ => ⟨c _ _ trivial, fun _ => trivial⟩,
    fun _ _ _ => ⟨c _ _ trivial, fun _ => ⟨a _, fun _ => trivial⟩⟩, fun _ _ _ => ⟨c _ _ trivial, fun _ => ⟨a _, fun _ => trivial⟩⟩,
    fun _ _ _ _ => ⟨c _ _ trivial, fun _ => ⟨a _, fun _ => ⟨a _, fun _ => trivial⟩⟩⟩,
    fun _ _ => (Only.each fun _ => by exact ⟨b _, fun _ => trivial⟩).bind fun _ => ⟨b _, fun _ => trivial⟩⟩
  refine near_of (restLaw G) (may := mayRead) (fits := fun _ _ => True) (fun k u => (u (all k)).elim) (Finset.nodup_toList _) (over₁ G) (.pure ())
    (fun _ => { keys := 0 }) (fun _ => rfl) (fun K x => by cases x <;> exact ⟨_, _, rfl, rfl⟩) (within (fun _ => rfl) (fun _ => rfl) fun _ _ _ => rfl) hv
    (fun _ => Fair.runOut (c := fun _ => false) (Inv := fun _ _ g => g.d = Finset.univ.toList ∧ g.dead = []) (fun q K g _ => fair_calm all (by simpa using hm)
      ((within (fun _ => trivial) (fun _ => trivial) fun _ _ => id).host q K fun x _ => by cases x <;> exact ⟨trivial, fun _ => trivial⟩) g) _ 0 _ _ (calls_none _) ⟨rfl, rfl⟩)
    (fun late => if late then open₁ G else open₀ G) fun late => ?_
  rw [avg_pure, lazy_named]
  refine congrArg _ (funext fun κ => ?_)
  have law (z : At G) : (lowLaw (restLaw G) (belowLaw G) (place₁ z)).map (as₁ z) = belowLaw G z := by
    rcases z with (x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | z <;> first | exact PMF.map_id _ | (cases x <;> exact PMF.map_id _)
  have back (z : At G) : back₁ (place₁ z) = some z := by
    rcases z with (x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | z <;> first | rfl | (cases x <;> rfl)
  rw [← tools.tables.1 _ _ _ _ _ _ _ place₁ as₁ _ (fun a b u => Option.some.inj ((back a).symm.trans ((congrArg back₁ u).trans (back b)))) law]
  refine congrArg (lazy _ · _ true) (Kit.joint _ _ _ _ _ (fun K => K.fallen.flatMap (ringOf κ)) (fun _ => κ) (ringOf κ) (fun _ => [])
    (fun _ _ => by cases late <;> rfl) (fun K x => ?_) (fun _ u _ => by cases late <;> cases u <;> rfl) (fun _ _ _ _ => by cases late <;> rfl)
    (fun _ _ _ _ _ => by cases late <;> rfl) (fun _ j s => ?_) (fun _ _ _ s => by simp only [List.append_nil]; cases late <;> rfl) (fun _ _ => rfl)
    (fun _ _ _ => by simp) (B ()) { keys := 0 })
  swap
  · simp only [over₁, serve_bind', Hop.via_bind, show_each, ringOf, ← List.append_assoc]
    cases late <;> rfl
  cases late
  · cases x <;> rfl
  cases x with
  | keyed y u =>
    simp only [over₁, Prog.serve]
    rw [Many.low_late (P := fun p => decide (p.2 = y ∧ mayRead p.1 (.inl u))) (by simp)]
    simp only [open₁, if_true, Vault.ask, bare]
    cases e : List.find? _ (K.fallen.flatMap (ringOf κ)) with
    | none =>
      rw [if_neg fun w => ?_]; · rfl
      obtain ⟨i, a, j, b⟩ := opened_iff.1 ⟨w.1, w.2.1⟩
      exact List.find?_eq_none.1 e (.inl u.pair, κ.1 u.pair) (List.mem_flatMap.2 ⟨i, a, List.mem_append_left _ (List.mem_ofFn.2 ⟨j, by rw [b]⟩)⟩)
        (decide_eq_true ⟨w.2.2.symm, rfl⟩)
    | some p =>
      have a := List.mem_of_find?_eq_some e
      have b : p.2 = y ∧ mayRead p.1 (.inl u) := by simpa using List.find?_some e
      obtain ⟨p | p, n⟩ := p
      swap; · exact b.2.elim
      obtain ⟨rfl, rfl⟩ : n = y ∧ p = u.pair := b
      have c : ∃ i ∈ K.fallen, ∃ j, pairOf i j = u.pair := by
        simp only [List.mem_flatMap, ringOf, List.mem_append, List.mem_ofFn, List.mem_singleton, Prod.mk.injEq, Sum.inl.injEq, reduceCtorEq, false_and, or_false] at a
        obtain ⟨i, a, j, b, -⟩ := a
        exact ⟨i, a, j, b⟩
      rw [if_pos ⟨(opened_iff.2 c).1, (opened_iff.2 c).2, ring_names a⟩]
      cases u <;> rfl
  | draw y s =>
    simp only [over₁, Prog.serve]
    rw [Many.low_late (P := fun p => decide (p.2 = y ∧ mayRead p.1 (.inr s))) (by simp), find_congr (P' := fun p => p.1.elim (fun _ => false) (κ.2 · = y)) fun p u => by
      have := ring_names u
      obtain ⟨p | p, n⟩ := p <;> simp_all [mayRead, nameOf], find_hedge]
    simp only [open₁, if_true, Vault.ask, bare]
    cases K.fallen.find? (κ.2 · = y) <;> rfl
  | _ => rfl

/-! ## The keys of the scheme -/
theorem countable_below : ∀ z, Countable (Below G z) := fun z => by
  have pt (x : Point G) : Countable x.Ans := by
    rcases x with _ | ⟨_, z⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    · infer_instance
    · cases z <;> infer_instance
    all_goals infer_instance
  rcases z with z | z
  · cases z <;> first | exact pt _ | infer_instance
  · cases z <;> infer_instance
/-- The oracles of the scheme among the cells. -/
def sunk : (z : Oracle G) → Low G (Oracle.Ans G z) | .inl z => .ask (.inr z) .ret | .inr x => base x
theorem lazy_sunk (p : Prog _ (Oracle.Ans G) Bool) : lazy (belowLaw G) (p.via sunk) (fun _ => none) = lazy (Oracle.law G) p fun _ => none := by
  have := tools.tables.1 _ _ _ _ _ (Oracle.law G) (belowLaw G) (Sum.elim .inr fun x => .inl (.base x)) (fun | .inl _ => id | .inr _ => id) p
    (by rintro (_ | _) (_ | _) u <;> cases u <;> rfl) fun | .inl _ => PMF.map_id _ | .inr _ => PMF.map_id _
  exact (congrArg (fun r => lazy (belowLaw G) (p.via r) fun _ => none) (funext fun z => by cases z <;> rfl)).trans this
theorem prim_real (K : Vault G) (i : Party G) (x : Want G) : (primOf i x).via ((open₀ G).plain K) = (x.real i (K.ring i).1 (K.ring i).2).via sunk := by
  have inw (l j v) : (using' (.mark l j i v)).via ((open₀ G).plain K) = (at' (.keyed ((K.ring i).1 j) (.mark l j i v))).via sunk := by
    show _ = (at' (.keyed (K.keys.1 (pairOf i j)) (.mark l j i v))).via sunk; rw [pair_comm i j]; rfl
  cases x with
  | check j th x y => exact (Hop.via_map ..).trans (Eq.trans (congrArg (_ <$> ·) (by
      show _ = (at' (.keyed (K.keys.1 (pairOf i j)) (.echo j i th x))).via sunk; rw [pair_comm i j]; rfl)) (Hop.via_map ..).symm)
  | expects v j y => exact (Hop.via_map ..).trans ((congrArg (_ <$> ·) (inw .view j v)).trans (Hop.via_map ..).symm)
  | due v s y => simp only [primOf, Want.real, Hop.via_map, via_mapM, inw]
  | close l v s last m => cases last <;> simp only [primOf, Want.real, Hop.via_bind, via_mapM, inw, if_true, Bool.false_eq_true, if_false] <;> rfl
  | _ => rfl
theorem keyed_le (B : Caller (Svc.Ans (G := G))) : (keyed G).chance B ≤ worth (open₀ G) ((thin G).run B) := by
  have := countable_below (G := G)
  rw [keyed, worth_thin, ← on_via sunk lazy_sunk]
  refine on_le _ (fun _ K t => K = bare t.2 ∧ t.1 = shown t.2) (fun g F F' h => ?_) (fun g x K t F F' e h => ?_) (fun g a _ _ _ => le_refl (fixed g (pure a) true)) B
  · refine (mean_draw ..).trans_le (le_of_le_of_eq ?_ (mean_draw ..).symm)
    exact avg_le_avg fun κ _ => (avg_pure ..).trans_le
      ((h _ _ (fun _ => none, { keys := κ }) ⟨rfl, funext fun _ => rfl⟩).trans_eq (avg_pure ..).symm)
  obtain ⟨_, K⟩ := t
  obtain ⟨rfl, rfl⟩ : _ = bare K ∧ _ = shown K := e
  have same (p : Low G x.Ans) (K' : Vault G) (u : shown K' = shown K) (l : (withKeys x (bare K)).via sunk = (·, bare K') <$> p)
      (r : Law.nest thinning (open₀ G).host x (shown K, K) = (·, shown K, K') <$> p) :
      avg (fixed g ((withKeys x (bare K)).via sunk)) F ≤ avg (fixed g (Law.nest thinning (open₀ G).host x (shown K, K))) F' := by
    rw [l, r, MoulinMajority.Sessions.mean_map, MoulinMajority.Sessions.mean_map]; exact avg_le_avg fun y _ => h _ _ _ ⟨rfl, u.symm⟩
  cases x with
  | ora z | side z => exact same (.ask (.inr z) .ret) K rfl rfl rfl
  | ask x => exact same (base x) K rfl rfl rfl
  | want i x =>
    rw [nest_want] at same
    rw [nest_want]
    by_cases u : K.Refuses i x
    · exact if_pos u ▸ same (pure x.junk) K rfl (congrArg _ (if_pos u)) (if_pos u)
    · refine same _ (K.noted i x) (by cases x <;> rfl) ((congrArg _ (if_neg u)).trans ((Hop.via_map ..).trans ?_)) ((if_neg u).trans (congrArg _ (prim_real ..)))
      cases x <;> rfl
  | fall i =>
    rw [nest_fall] at same
    rw [nest_fall]
    by_cases u : i ∈ K.fallen
    · exact same (pure (K.ring i)) K rfl (congrArg (fun v => Prog.ret (K.ring i, v)) (if_pos u)) (if_pos u)
    · rw [if_neg u, MoulinMajority.Sessions.mean_bind]
      refine (mean_ret g _ F).trans_le ((avg_const ..).symm.trans_le (avg_le_avg fun k hk => ?_))
      obtain rfl : k = K.ring i := (PMF.mem_support_pure_iff ..).1 hk
      rw [MoulinMajority.Sessions.mean_map]
      exact (avg_const ..).symm.trans_le (avg_le_avg fun d _ => h _ _ _ ⟨if_neg u, shown_fell rfl rfl⟩)
end MoulinMajority.Adaptive.Sealed.OnBytes.Thin
