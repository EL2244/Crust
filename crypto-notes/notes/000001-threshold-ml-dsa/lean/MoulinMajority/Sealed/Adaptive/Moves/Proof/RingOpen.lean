import MoulinMajority.Sealed.Adaptive.Moves.Proof.RingBase
/-! # Keys and purses, with each ciphertext and each pair key formed once -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Ringing
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room
open MoulinMajority.Sessions (Mac Upto serve_bind' via_call' mean_map mean_bind mean_draw mean_ret)
open MoulinMajority.Threshold (serve_map')
open MoulinMajority.Sealed (via_mapM Only.mapM')
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Many (runOut Up low lowLaw Ghost Fair)
open MoulinMajority.Adaptive.Sealed.OnBytes.Thin (Single pair_comm upto_only only_more)
open scoped ENNReal
set_option exponentiation.threshold 600
variable {G : Setup} {Z α β : Type} {U : Z → Type}
attribute [local irreducible] pairOf

section
variable {Q M σ τ A B : Type} {R : Q → Type}
theorem lookup_head [BEq A] [LawfulBEq A] (l : List (A × B)) (a k : A) (b : B) : ((a, b) :: l).lookup k = if k = a then some b else l.lookup k := by
  rw [List.lookup_cons]; split_ifs with e
  · rw [beq_iff_eq.2 e]
  · rw [beq_eq_false_iff_ne.2 e]
theorem lookup_snoc [BEq A] [LawfulBEq A] (l : List (A × B)) (a k : A) (b : B) :
    (l ++ [(a, b)]).lookup k = (l.lookup k).or (if k = a then some b else none) := by rw [List.lookup_append, lookup_head]; rfl
/-- A simulation at a fixed table, for callers whose paths meet P. -/
theorem fixed_path (g : (z : Z) → U z) {h : (x : Q) → σ → Prog Z U (R x × σ)} {h' : (x : Q) → τ → Prog Z U (R x × τ)} (P : Prog Q R Bool → M → Prop)
    (ok : Q → M → Prop) (upd : (x : Q) → R x → M → M) (draw : ∀ (β : Type) (q : PMF β) k m, P (.draw q k) m → ∀ b ∈ q.support, P (k b) m)
    (ask : ∀ x k m, P (.ask x k) m → ok x m ∧ ∀ r, P (k r) (upd x r m)) (Rel : M → σ → τ → Prop)
    (step : ∀ x m s t F F', ok x m → Rel m s t → (∀ r s' t', Rel (upd x r m) s' t' → F (r, s') ≤ F' (r, t')) →
      avg (fixed g (h x s)) F ≤ avg (fixed g (h' x t)) F') (p : Prog Q R Bool) :
    ∀ m s t, P p m → Rel m s t → fixed g (runOut p h s) true ≤ fixed g (runOut p h' t) true := by
  induction p with
  | ret a => intros; exact le_rfl
  | draw q k ih =>
    intro m s t u r
    exact (bind_true _ _).trans_le ((avg_le_avg fun b hb => ih b m s t (draw _ q k m u b hb) r).trans (bind_true _ _).ge)
  | ask x k ih =>
    intro m s t u r
    rw [Many.runOut_ask, Many.runOut_ask, fixed_bind, fixed_bind, bind_true, bind_true]
    exact step x m s t _ _ (ask x k m u).1 r fun y s' t' v => ih y _ s' t' ((ask x k m u).2 y) v
variable {g : (z : Z) → U z}
theorem fixed_then {p : Prog Z U α} {a} (h : fixed g p = .pure a) (f : α → Prog Z U β) : fixed g (p >>= f) = fixed g (f a) := by rw [fixed_bind, h, PMF.pure_bind]
theorem fixed_mapM {f : A → Prog Z U α} {v : A → α} {l : List A} (h : ∀ a ∈ l, fixed g (f a) = .pure (v a)) : fixed g (l.mapM f) = .pure (l.map v) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, fixed_then (h a (.head _)), fixed_then (ih fun b u => h b (.tail _ u))]; rfl
theorem lookup_graph [BEq A] [LawfulBEq A] (v : A → B) {l : List A} {a} (h : a ∈ l) : (l.map fun a => (a, v a)).lookup a = some (v a) := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [List.map_cons, lookup_head]; split_ifs with e
    exacts [e ▸ rfl, ih ((List.mem_cons.1 h).resolve_left e)]
end

/-! ## What the caller has been given -/
structure Trail (G : Setup) where
  (cts : List (Party G × Party G × Ct)) (names : List (Party G × Party G × Handle G)) (drawn : List (Party G × Source))
def Trail.ok : Svc G → Trail G → Prop
  | .wish i (.send s _ _), m => (i, s) ∈ m.drawn
  | .wish i (.old κ x), m => ∀ j ∈ peers i x, ∀ h ∈ κ j, (i, j, h) ∈ m.names
  | .wish i (.flow j h ..), m => ∀ h' ∈ h, j ≠ i ∧ (i, j, h'.from i j) ∈ m.cts
  | _, _ => True
def Trail.upd : (x : Svc G) → x.Ans → Trail G → Trail G
  | .wish i (.send _ _ j), c, m => { m with cts := (i, j, c) :: m.cts }
  | .wish i (.old _ (.nonce s)), _, m => { m with drawn := (i, s) :: m.drawn }
  | .wish i (.flow j h ..), _, m => { m with names := h.toList.map (i, j, ·) ++ m.names }
  | _, _, m => m
theorem trail_ask (x : Svc G) (k : x.Ans → Served G Bool) (m : Trail G) (h : Owned (.ask x k) m.cts m.names ∧ Drew (.ask x k) m.drawn) :
    m.ok x ∧ ∀ r, Owned (k r) (m.upd x r).cts (m.upd x r).names ∧ Drew (k r) (m.upd x r).drawn := by
  rcases x with _ | _ | _ | _ | _ | _ | ⟨i, ⟨κ, x⟩ | _ | _ | _ | _ | _⟩
  case wish.old => cases x <;> exact ⟨h.1.1, fun r => ⟨h.1.2 r, h.2 r⟩⟩
  case wish.send => exact ⟨h.2.1, fun r => ⟨h.1.2 r, h.2.2 r⟩⟩
  case wish.flow => exact ⟨h.1.1, fun r => ⟨h.1.2 r, h.2 r⟩⟩
  all_goals exact ⟨trivial, fun r => ⟨h.1 r, h.2 r⟩⟩

/-! ## The oracles of the scheme among the cells -/
theorem countable_below : ∀ z, Countable (Below G z) := fun z => by
  have mo (x : More G) : Countable x.Ans := by cases x <;> infer_instance
  have pt (x : Spot G) : Countable x.Ans := by rcases x with _ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> infer_instance
  rcases z with (z | z) | z
  · cases z <;> first | exact pt _ | infer_instance
  · cases z <;> first | exact mo _ | infer_instance
  · exact Thin.countable_below (G := G) (.inr z)
def sunk : (z : Oracle G) → Low G (Oracle.Ans G z) | .inl (.inl z) => .ask (.inr z) .ret | .inl (.inr x) => base x | .inr x => peek (.base x)
theorem lazy_sunk (p : Prog _ (Oracle.Ans G) Bool) : lazy (belowLaw G) (p.via sunk) (fun _ => none) = lazy (Oracle.law G) p fun _ => none := by
  have := tools.tables.1 _ _ _ _ _ (Oracle.law G) (belowLaw G) (Sum.elim (Sum.elim .inr fun x => .inl (.inl (.base x))) fun x => .inl (.inr (.base x)))
    (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) p
    (by rintro ((_ | _) | _) ((_ | _) | _) u <;> cases u <;> rfl) fun | .inl (.inl _) => PMF.map_id _ | .inl (.inr _) => PMF.map_id _ | .inr _ => PMF.map_id _
  exact (congrArg (fun r => lazy (belowLaw G) (p.via r) fun _ => none) (funext fun z => by rcases z with (_ | _) | _ <;> rfl)).trans this
variable (W : Gear G)
/-- The answers of machine i with the purse b, to code that makes no ciphertext. -/
def reading (i : Party G) (b : Purse G) : (z : Oracle G ⊕ Kem G) → Low G (Two (Oracle.Ans G) Kem.Ans z)
  | .inl z => sunk z
  | .inr (.secret j c) => pure (if j = i then decaps W b.seed c else (b.made.lookup (j, c)).getD 0)
  | .inr (.encaps ..) => pure 0
def Reads : Oracle G ⊕ Kem G → Prop | .inr (.encaps ..) => False | _ => True
theorem serve_reads (i : Party G) (b : Purse G) {p : Real G α} (h : Only Reads p) : (p.serve (Purse.use W i) b).via sunk = (·, b) <$> p.via (reading W i b) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun y => ih y (h y))
  | ask x k ih =>
    rcases x with z | _ | _
    · exact (congrArg (sunk z >>= ·) (funext fun y => ih y (h.2 y))).trans (_root_.map_bind ..).symm
    · exact h.1.elim
    · exact ih _ (h.2 _)
theorem reads_key (i : Party G) (spare j o) : Only Reads (keyOf i spare j o) := by
  cases o; exacts [trivial, ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩⟩]
/-- The points of OnBytes/Process, as party i reads them under the names κ. -/
def spotted (i : Party G) (κ : Ring G) : (z : OnBytes.Oracle G) → Real G (OnBytes.Oracle.Ans G z)
  | .inl z => .ask (.inl (.inl (.inl z))) .ret | .inr y => unspot i κ y <$> point (spot i κ y)
theorem real_old (i : Party G) (spare hedge κ x) : Wish.real i spare hedge (.old κ x) = ((peers i x).mapM fun j => (j, ·) <$> keyOf i spare j (κ j)) >>= fun l =>
    (x.real i (fun j => (l.lookup j).getD 0) hedge).via (spotted i κ) := rfl
theorem reads_old (i : Party G) (κ) (p : Prog (OnBytes.Oracle G) (OnBytes.Oracle.Ans G) α) : Only Reads (p.via (spotted i κ)) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => cases x <;> exact ⟨trivial, fun _ => ih _⟩
theorem real_answering (i b) (κ : Ring G) (K : Vault G) (keys : Party G → Dig) (x : Want G) : ((x.real i keys (K.keys.2 i)).via (spotted i κ)).via (reading W i b) =
    answering i κ (fun z => .ask (.inr z) .ret) base (fun c => (secretly c).via ((open₀ G).plain K)) (fun j u => locked base (keys j) (κ j) κ.new u) x := by
  have one (k u j) (e : peer i u = j) : ((at' (.keyed k u)).via (spotted i κ)).via (reading W i b) = locked base k (κ j) κ.new u := by subst e; cases u <;> rfl
  have out (j) : (if i = i then j else i) = j := if_pos rfl
  have inw (j) : (if j = i then i else j) = j := by split_ifs with e; exacts [e.symm, rfl]
  have give (l j v) := one (keys j) (.mark l i j v) j (out j)
  have due (l j v) := one (keys j) (.mark l j i v) j (inw j)
  cases x with
  | runKey j => exact one _ _ j (by unfold peer pairOf; rcases le_total i j with l | l <;> simp [l, inw])
  | tag j => exact one _ _ j (out j)
  | check j th e => simp only [Want.real, answering, Hop.via_map, one _ (.echo j i th e) j (inw j)]
  | expects => simp only [Want.real, answering, Hop.via_map, due]
  | due => simp only [Want.real, answering, Hop.via_map, via_mapM, due]
  | close l v s last m => cases last <;> simp only [Want.real, answering, Hop.via_bind, via_mapM, if_true, Bool.false_eq_true, if_false, give, due] <;> rfl
  | _ => rfl

/-! ## The relation -/
variable (g : (z : At G) → Below G z)
def Has (F : Hand G) (z : Party G × Party G × Ct) : Prop := (F.kept.lookup z).isSome
/-- The value of the key behind a name, and the coins of a ciphertext. -/
def keyAt (F : Hand G) (i j : Party G) (h : Handle G) : Dig :=
  joined (g (.inl (.inr (.base (.half ((F.kept.lookup (i, j, h.from i j)).getD (List.ofFn (0 : Short))) (h.input i j))))))
    (g (.inl (.inr (.base (.half (List.ofFn (decaps W (F.seeds i) (h.from j i))) (h.input j i))))))
def coinsAt (κ : Keys G) (x : Party G × Source × Deal G × Party G) : Short := eval g ((open₀ G).coins κ x.1 x.2.1 x.2.2.1 x.2.2.2)
structure Same (m : Trail G) (b : Party G → Purse G) (F : Hand G) (K : Vault G) : Prop where
  (noted : Noted F K) (seed : ∀ i, (b i).seed = F.seeds i) (pk : ∀ i, (b i).pk = publicKeys W F.seeds)
  made : ∀ i j c, F.kept.lookup (i, j, c) = ((b i).made.lookup (j, c)).map List.ofFn
  sends : ∀ x c, F.sends.lookup x = some c → c = (F.sent W x (coinsAt g K.keys x)).1 ∧ Has F (x.1, x.2.2.2, c)
  keys : ∀ i j h y, F.keys.lookup (i, j, h) = some y → Has F (i, j, h.from i j) ∧ y = keyAt W g F i j h
  cts : ∀ z ∈ m.cts, z.1 ∉ K.fallen → Has F z
  names : ∀ z ∈ m.names, z.1 ∉ K.fallen → z.2.1 ≠ z.1 ∧ Has F (z.1, z.2.1, z.2.2.from z.1 z.2.1)
  drawn : ∀ z ∈ m.drawn, z.1 ∉ K.fallen → z ∈ K.sources
variable {W g} {m : Trail G} {b : Party G → Purse G} {F : Hand G} {K : Vault G} {i : Party G}
theorem Same.key (s : Same W g m b F K) (j o) (u : ∀ h ∈ o, j ≠ i) : fixed g ((keyOf i (K.ring i).1 j o).via (reading W i (b i))) =
    .pure (o.elim (K.keys.1 (pairOf i j)) (keyAt W g F i j)) := by
  rcases o with _ | h
  · rfl
  have e : List.ofFn (if j = i then decaps W (b i).seed (h.from i j) else ((b i).made.lookup (j, h.from i j)).getD 0) =
      (F.kept.lookup (i, j, h.from i j)).getD (List.ofFn (0 : Short)) := by
    rw [if_neg (u h rfl), s.made]; cases (b i).made.lookup (j, h.from i j) <;> rfl
  have e' : (if i = i then decaps W (b i).seed (h.from j i) else ((b i).made.lookup (i, h.from j i)).getD 0) = decaps W (F.seeds i) (h.from j i) := by
    rw [if_pos rfl, s.seed]
  rw [Option.elim_some, keyAt, ← e, ← e']; rfl
theorem Same.form (s : Same W g m b F K) (j o) (u : ∀ h ∈ o, Has F (i, j, h.from i j)) : ∃ k, fixed g ((F.form W i (j, o)).via ((open₀ G).plain K)) =
    .pure { F with keys := F.keys ++ k } ∧ Same W g m b { F with keys := F.keys ++ k } K ∧ ∀ h ∈ o, ((F.keys ++ k).lookup (i, j, h)).isSome := by
  have none : fixed g ((pure F : Prims G _).via ((open₀ G).plain K)) = .pure { F with keys := F.keys ++ [] } ∧ Same W g m b { F with keys := F.keys ++ [] } K := by
    rw [List.append_nil]; exact ⟨rfl, s⟩
  rcases o with _ | h
  · exact ⟨[], none.1, none.2, nofun⟩
  simp only [Hand.form, Option.elim_some]
  split_ifs with e
  · exact ⟨[], none.1, none.2, fun _ v => by cases v; rwa [List.append_nil]⟩
  refine ⟨[((i, j, h), keyAt W g F i j h)], rfl, { s with noted := { s.noted with }, keys := fun i' j' h' y v => ?_ }, fun _ v => by cases v; simp [lookup_snoc]⟩
  rw [lookup_snoc, Option.or_eq_some_iff] at v
  rcases v with v | ⟨-, v⟩
  · exact s.keys _ _ _ _ v
  · split_ifs at v with w
    cases w; cases v; exact ⟨u h rfl, rfl⟩
theorem Same.forms (l : List (Party G × Option (Handle G))) : ∀ {F}, Same W g m b F K → (∀ x ∈ l, ∀ h ∈ x.2, Has F (i, x.1, h.from i x.1)) →
    ∃ k, fixed g ((l.foldlM (Hand.form W i) F).via ((open₀ G).plain K)) = .pure { F with keys := F.keys ++ k } ∧
      Same W g m b { F with keys := F.keys ++ k } K ∧ ∀ x ∈ l, ∀ h ∈ x.2, ((F.keys ++ k).lookup (i, x.1, h)).isSome := by
  induction l with
  | nil => exact fun s _ => ⟨[], by rw [List.append_nil]; rfl, by rw [List.append_nil]; exact s, nofun⟩
  | cons x l ih =>
    intro F s u
    obtain ⟨k, e, s', a⟩ := s.form x.1 x.2 (u x (.head _))
    obtain ⟨k', e', s'', a'⟩ := ih s' fun y v => u y (.tail _ v)
    refine ⟨k ++ k', ?_, by rw [← List.append_assoc]; exact s'', List.forall_mem_cons.2 ⟨fun h v => ?_, by rw [← List.append_assoc]; exact a'⟩⟩
    · rw [List.foldlM_cons, Hop.via_bind, fixed_then e, e', List.append_assoc]
    · rw [← List.append_assoc, List.lookup_append, Option.isSome_or, a h v]; rfl
theorem Same.under (s : Same W g m b F K) {j o} (a : ∀ h ∈ o, (F.keys.lookup (i, j, h)).isSome) (R) (u : Keyed G) (e : u.pair = pairOf i j) :
    (F.under i j o R u).via ((open₀ G).plain K) = locked base (o.elim (K.keys.1 (pairOf i j)) (keyAt W g F i j)) o R u := by
  rcases o with _ | h
  · rw [← e]; exact bind_pure (locked base _ none R u)
  · obtain ⟨y, v⟩ := Option.isSome_iff_exists.1 (a h rfl)
    rw [Option.elim_some, ← (s.keys _ _ _ _ v).2, Hand.under, Option.elim_some, v]; cases u <;> rfl
theorem Same.padded (s : Same W g m b F K) {j o} (a : ∀ h ∈ o, (F.keys.lookup (i, j, h)).isSome) (R rid) (x : Party G × Party G) (e : pairOf x.1 x.2 = pairOf i j) :
    (F.padded i j o R rid x).via ((open₀ G).plain K) = peek (.base (.pad (o.elim (K.keys.1 (pairOf i j)) (keyAt W g F i j)) rid (marks o R x.1 x.2))) := by
  rcases o with _ | h
  · rw [← e]; rfl
  · obtain ⟨y, v⟩ := Option.isSome_iff_exists.1 (a h rfl)
    rw [Option.elim_some, ← (s.keys _ _ _ _ v).2, Hand.padded, Option.elim_some, v]; rfl
theorem Same.sent (s : Same W g m b F K) {u t j} (n : F.sends.lookup (i, u, t, j) = none) :
    let c := coinsAt g K.keys (i, u, t, j); let y := encaps W (publicKeys W F.seeds j) c
    Same W g { m with cts := (i, j, y.1) :: m.cts } (update b i { b i with made := (b i).made ++ [((j, y.1), y.2)] }) (F.sent W (i, u, t, j) c).2 K := by
  intro c y
  have has {z} (v : Has F z) : Has (F.sent W (i, u, t, j) c).2 z ∧ (F.sent W (i, u, t, j) c).2.kept.lookup z = F.kept.lookup z := by
    obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 v
    simp only [Has, Hand.sent, List.lookup_append, e]; exact ⟨rfl, rfl⟩
  have new : Has (F.sent W (i, u, t, j) c).2 (i, j, y.1) := by simp [Has, Hand.sent, lookup_snoc, y]
  refine ⟨{ s.noted with }, fun k => ?_, fun k => ?_, fun i' j' c' => ?_, fun x c' v => ?_, fun i' j' h k v => ⟨(has (s.keys _ _ _ _ v).1).1, ?_⟩,
    List.forall_mem_cons.2 ⟨fun _ => new, fun z v w => (has (s.cts z v w)).1⟩, fun z v w => ⟨(s.names z v w).1, (has (s.names z v w).2).1⟩, s.drawn⟩
  · by_cases e : k = i
    · subst e; rw [update_self]; exact s.seed k
    · rw [update_of_ne e]; exact s.seed k
  · by_cases e : k = i
    · subst e; rw [update_self]; exact s.pk k
    · rw [update_of_ne e]; exact s.pk k
  · show (F.kept ++ [((i, j, y.1), List.ofFn y.2)]).lookup _ = _
    rw [lookup_snoc, s.made]
    by_cases e : i' = i
    · subst e; rw [update_self, lookup_snoc]
      cases (b i').made.lookup (j', c') with
      | some => rfl
      | none => by_cases w : (j', c') = (j, y.1) <;> simp [w]
    · rw [update_of_ne e, if_neg fun w => e (congrArg (·.1) w), Option.or_none]
  · rw [show (F.sent W (i, u, t, j) c).2.sends = ((i, u, t, j), y.1) :: F.sends from rfl, lookup_head] at v
    split_ifs at v with e
    · cases e; cases v; exact ⟨rfl, new⟩
    · exact ⟨(s.sends x c' v).1, (has (s.sends x c' v).2).1⟩
  · rw [(s.keys _ _ _ _ v).2, keyAt, keyAt, (has (s.keys _ _ _ _ v).1).2]; rfl
theorem Same.again (s : Same W g m b F K) {j c y} (h : Has F (i, j, c)) :
    Same W g { m with cts := (i, j, c) :: m.cts } (update b i { b i with made := (b i).made ++ [((j, c), y)] }) F K := by
  refine { s with seed := fun k => ?_, pk := fun k => ?_, made := fun i' j' c' => ?_, cts := List.forall_mem_cons.2 ⟨fun _ => h, s.cts⟩ }
  · by_cases e : k = i
    · subst e; rw [update_self]; exact s.seed k
    · rw [update_of_ne e]; exact s.seed k
  · by_cases e : k = i
    · subst e; rw [update_self]; exact s.pk k
    · rw [update_of_ne e]; exact s.pk k
  · by_cases e : i' = i
    · subst e; rw [update_self, lookup_snoc, s.made]
      split_ifs with w
      · cases w; rw [Has, s.made, Option.isSome_map] at h
        obtain ⟨_, v⟩ := Option.isSome_iff_exists.1 h
        rw [v]; rfl
      · rw [Option.or_none]
    · rw [update_of_ne e, s.made]
theorem open_step (x : Svc G) (m : Trail G) (s : Vault G × (Party G → Purse G)) (t : Hand G × Vault G) (Φ Φ') (ok : m.ok x)
    (r : s.1 = Thin.bare t.2 ∧ Same W g m s.2 t.1 t.2) (h : ∀ y s' (t' : Hand G × Vault G), s'.1 = Thin.bare t'.2 ∧ Same W g (m.upd x y) s'.2 t'.1 t'.2 → Φ (y, s') ≤ Φ' (y, t')) :
    avg (fixed g ((withKeys W x s).via sunk)) Φ ≤ avg (fixed g (Law.nest (thinning W) (open₀ G).host x t)) Φ' := by
  obtain ⟨_, b⟩ := s; obtain ⟨F, K⟩ := t
  obtain ⟨rfl, s⟩ : _ = Thin.bare K ∧ Same W g m b F K := r
  have same (p : Low G x.Ans) (b' F' K') (u : ∀ y, Same W g (m.upd x y) b' F' K')
      (l : fixed g ((withKeys W x (Thin.bare K, b)).via sunk) = fixed g ((·, Thin.bare K', b') <$> p))
      (r : fixed g (Law.nest (thinning W) (open₀ G).host x (F, K)) = fixed g ((·, F', K') <$> p)) :
      avg (fixed g ((withKeys W x (Thin.bare K, b)).via sunk)) Φ ≤ avg (fixed g (Law.nest (thinning W) (open₀ G).host x (F, K))) Φ' := by
    rw [l, r, Sessions.mean_map, Sessions.mean_map]; exact avg_le_avg fun y _ => h _ _ _ ⟨rfl, u y⟩
  cases x with
  | ora z | side z => exact same (.ask (.inr z) .ret) b F K (fun _ => s) rfl rfl
  | ask x => exact same (base x) b F K (fun _ => s) rfl rfl
  | more x => exact same (peek (.base x)) b F K (fun _ => s) rfl rfl
  | pk j => exact same (pure (publicKeys W F.seeds j)) b F K (fun _ => s) (congrArg (fun k : Party G → Bytes => PMF.pure (k j, _)) (s.pk j)) rfl
  | fall i =>
    have e : ({ b i with made := [] } : Purse G) = { seed := F.seeds i, pk := publicKeys W F.seeds } := congrArg₂ (Purse.mk · · []) (s.seed i) (s.pk i)
    rw [nest_fall _ W s.noted] at same ⊢
    by_cases u : i ∈ K.fallen
    · exact same (pure (F.store W i (K.ring i))) b F K (fun _ => s) (by simp only [withKeys, e]; rw [if_pos (show i ∈ (Thin.bare K).fallen from u)]; rfl)
        (by rw [if_pos u]; rfl)
    · rw [if_neg u, withKeys, e, if_neg (show i ∉ (Thin.bare K).fallen from u)]
      refine (Sessions.mean_ret g _ Φ).trans_le (le_of_le_of_eq ?_ (Sessions.mean_map g ((K.sources.filter (·.1 = i)).mapM fun x => (open₀ G).opened K.keys i x.2) _ Φ').symm)
      have sub {z : Party G} (d) (w : z ∉ ({ K with fallen := K.fallen ++ [i], draws := K.draws ++ d } : Vault G).fallen) : z ∉ K.fallen :=
        fun v => w (List.mem_append_left _ v)
      exact (avg_const ..).symm.trans_le (avg_le_avg fun d _ => h _ _ (F.fell i (K.ring i), _) ⟨rfl, { s with
        noted := s.noted.fell i d, cts := fun z v w => s.cts z v (sub d w), names := fun z v w => s.names z v (sub d w), drawn := fun z v w => s.drawn z v (sub d w) }⟩)
  | wish i x =>
    rw [nest_wish _ W s.noted] at same ⊢
    by_cases u : Refused K i x
    · refine same (pure x.junk) b F K (fun y => ?_) (congrArg (fun p => fixed g (Prog.via sunk p)) (if_pos u)) (congrArg _ (if_pos u))
      rcases x with ⟨κ, x⟩ | _ | ⟨w, t, j⟩ | ⟨j, o, _⟩ | _ | _
      · cases x <;> first | exact s | exact { s with drawn := List.forall_mem_cons.2 ⟨fun v => (v (u.resolve_right id)).elim, s.drawn⟩ }
      · exact s
      · exact { s with cts := List.forall_mem_cons.2 ⟨fun v => (u.elim v fun a => a (s.drawn _ ok v)).elim, s.cts⟩ }
      · refine { s with names := List.forall_mem_append.2 ⟨fun z a v => ?_, s.names⟩ }
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 a
        exact (v (u.resolve_right id)).elim
      all_goals exact s
    have st : i ∉ K.fallen := fun v => u (.inl v)
    have reads (o : Only Reads (x.real i (K.ring i).1 (K.ring i).2)) : (withKeys W (.wish i x) (Thin.bare K, b)).via sunk =
        (·, Thin.bare (after K i x), b) <$> (x.real i (K.ring i).1 (K.ring i).2).via (reading W i (b i)) := by
      refine (congrArg _ (if_neg u)).trans ((Hop.via_map ..).trans ?_)
      refine (congrArg _ (serve_reads W i (b i) o)).trans ((Functor.map_map ..).trans (congrArg (· <$> _) (funext fun y => ?_)))
      simp only [update_eq_self]
      rcases x with ⟨κ, x⟩ | _ | _ | _ | _ | _ <;> first | rfl | (cases x <;> rfl)
    rw [if_neg u] at same ⊢
    cases x with
    | cts c => exact same (base (.hash (.part c.bytes))) b F K (fun _ => s) (congrArg _ (reads ⟨trivial, fun _ => trivial⟩)) rfl
    | context parts ρ ρ' => exact same (peek (.base (.context parts ρ ρ'))) b F K (fun _ => s) (congrArg _ (reads ⟨trivial, fun _ => trivial⟩)) rfl
    | wide w th =>
      exact same ((Wish.real i (K.ring i).1 (K.ring i).2 (.wide w th)).via (reading W i (b i))) b F K (fun _ => s)
        (congrArg _ (reads ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩⟩⟩)) rfl
    | send w t j =>
      let c := coinsAt g K.keys (i, w, t, j); let y := encaps W (publicKeys W F.seeds j) c
      have l : fixed g ((withKeys W (.wish i (.send w t j)) (Thin.bare K, b)).via sunk) =
          .pure (y.1, Thin.bare K, update b i { b i with made := (b i).made ++ [((j, y.1), y.2)] }) := by
        refine (congrArg (fun p => fixed g (Prog.via sunk p)) (if_neg u)).trans ?_
        simp only [y, ← s.pk i]; rfl
      rw [l, avg_pure, Hand.wish]
      cases e : F.sends.lookup (i, w, t, j) with
      | none => exact (h y.1 (_, _) ((F.sent W (i, w, t, j) c).2, K) ⟨rfl, s.sent e⟩).trans_eq (avg_pure ..).symm
      | some c' =>
        obtain ⟨rfl, a⟩ := s.sends _ _ e
        exact (h y.1 (_, _) (F, K) ⟨rfl, s.again (i := i) a⟩).trans_eq (avg_pure ..).symm
    | flow j o rid out R =>
      obtain ⟨k, e, s', a⟩ := s.form (i := i) j o fun h v => s.cts _ (ok h v).2 st
      let y := o.elim (K.keys.1 (pairOf i j)) (keyAt W g F i j)
      let x := if out then (i, j) else (j, i)
      refine same (do
          let rk ← base (.keyed y (.run rid (rising o R (pairOf i j))))
          pure (update (← base (.streams rk (nums o R x.1 x.2))) .online (← peek (.base (.pad y rid (marks o R x.1 x.2)))))) b _ K
        (fun _ => { s' with names := List.forall_mem_append.2 ⟨fun z v _ => ?_, s'.names⟩ }) ?_ ?_
      · obtain ⟨h, v, rfl⟩ := List.mem_map.1 v
        exact ⟨(ok h (by simpa using v)).1, s.cts _ (ok h (by simpa using v)).2 st⟩
      · rw [reads ((reads_key ..).bind fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩), fixed_map, fixed_map]
        exact congrArg _ ((congrArg _ (Hop.via_bind ..)).trans (fixed_then (s.key j o fun h v => (ok h v).1) _))
      · rw [Hand.wish, Hop.via_bind, _root_.map_bind, fixed_then e]
        simp only [Hop.via_bind, s'.under a R (.run rid (pairOf i j)) rfl, s'.padded a R rid x (by cases out; exacts [pair_comm .., rfl]), x]
        rfl
    | old κ x =>
      obtain ⟨k, e, s', a⟩ := Same.forms (i := i) ((peers i x).map fun j => (j, κ j)) s fun y v h w => by
        obtain ⟨j, v', rfl⟩ := List.mem_map.1 v
        exact (s.names _ (ok j v' h w) st).2
      let y (j) := (κ j).elim (K.keys.1 (pairOf i j)) (keyAt W g F i j)
      refine same (answering i κ (fun z => .ask (.inr z) .ret) base (fun c => (secretly c).via ((open₀ G).plain K)) (fun j u => locked base (y j) (κ j) κ.new u) x) b
        { F with keys := F.keys ++ k, notes := F.notes.noted i x } (K.noted i x) (fun _ => ?_) ?_ ?_
      · cases x <;> first | exact s' | exact { s' with
          noted := ⟨s.noted.fallen, congrArg (_ :: ·) s.noted.sources, s.noted.rings⟩
          drawn := List.forall_mem_cons.2 ⟨fun _ => .head _, fun z v w => .tail _ (s.drawn z v w)⟩ }
      · rw [reads (real_old .. ▸ (Only.mapM' (fun j => (reads_key i _ j (κ j)).map _) _).bind fun _ => reads_old ..), fixed_map, fixed_map]
        refine congrArg _ ?_
        rw [real_old, Hop.via_bind, via_mapM, fixed_then (fixed_mapM (v := fun j => (j, y j)) fun j v => by
          rw [Hop.via_map, fixed_map, s.key j (κ j) fun h w => (s.names _ (ok j v h w) st).1, PMF.pure_map])]
        exact congrArg _ ((real_answering W i (b i) κ K _ x).trans (answering_same x (fun _ => rfl) (fun _ _ => rfl) fun j v u _ => by rw [lookup_graph y v]; rfl))
      · rw [Hand.wish, Hop.via_bind, _root_.map_bind, fixed_then e, Hop.via_map, Functor.map_map, answering_via]
        exact congrArg _ (congrArg _ (answering_same x (fun _ => rfl) (fun _ _ => rfl) fun j v u w => s'.under (a (j, κ j) (List.mem_map_of_mem v)) _ u w))
theorem keyed_le (W : Gear G) (B : Caller (Svc.Ans (G := G))) (o : Owns B) (d : Drew (B ()) []) : (keyed W).chance B ≤ worth (open₀ G) ((thin W).run B) := by
  have := countable_below (G := G)
  rw [keyed, worth_thin, chance_on]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_le_avg fun _ _ => (avg_le_avg fun _ _ => PMF.coe_le_one _ _).trans_eq (avg_const ..)).trans_eq
    (avg_const ..))) ((lazy_drawn ..).trans_le (avg_le_avg fun κ _ => (lazy_drawn ..).trans_le (avg_le_avg fun x _ => ?_)))
  refine (congrArg (· true) (lazy_sunk (runOut (B ()) (withKeys W) ({ keys := κ }, fun i => { seed := x i, pk := publicKeys W x })))).symm.trans_le ?_
  have := Hop.lazy_le (belowLaw G) ((runOut (B ()) (withKeys W) ({ keys := κ }, fun i => { seed := x i, pk := publicKeys W x })).via sunk)
    (runOut (B ()) (Law.nest (thinning W) (open₀ G).host) ({ seeds := x }, { keys := κ })) (pure false) 1 0 fun g => by
      rw [one_mul, add_zero, runOut, Hop.via_bind, Hop.via_serve]
      exact le_add_right (fixed_path g (fun p (m : Trail G) => Owned p m.cts m.names ∧ Drew p m.drawn) Trail.ok Trail.upd (fun _ _ _ _ u b v => ⟨u.1 b v, u.2 b v⟩)
        trail_ask (fun m s t => s.1 = Thin.bare t.2 ∧ Same W g m s.2 t.1 t.2) open_step (B ()) ⟨[], [], []⟩ _ _ ⟨o, d⟩
        ⟨rfl, ⟨rfl, rfl, nofun⟩, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, nofun, nofun, nofun, nofun, nofun⟩)
  simpa [lazy_pure] using this
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Ringing
