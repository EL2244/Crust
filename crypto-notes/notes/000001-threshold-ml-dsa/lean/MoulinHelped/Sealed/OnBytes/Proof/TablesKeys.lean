import MoulinHelped.Sealed.OnBytes.Proof.TablesBase
import MoulinHelped.Sealed.OnBytes.Proof.World
import Common.Hops.Proof.Table
/-! # Pair keys of honest pairs and hedges are hidden -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof MoulinHelped.Threshold
open scoped ENNReal
variable {G : Setup} {V α β : Type}
attribute [local irreducible] pairOf

abbrev Holder (G : Setup) := (Party G × Party G) ⊕ Party G
def mix (K : Keys G) (f : Holder G → Dig) : Keys G :=
  (fun p => if Shut p then f (.inl p) else K.1 p, fun i => if i ∈ G.corrupt then K.2 i else f (.inr i))
theorem avg_mix (F : Keys G → ℝ≥0∞) : avg (unif (Keys G)) F = avg (unif (Holder G → Dig)) fun f => avg (unif (Keys G)) fun K => F (mix K f) := by
  let e : (Holder G → Dig) × Keys G ≃ (Holder G → Dig) × Keys G := Function.Involutive.toPerm (fun x =>
    (Sum.elim (fun p => if Shut p then x.2.1 p else x.1 (.inl p)) fun i => if i ∈ G.corrupt then x.1 (.inr i) else x.2.2 i, mix x.2 x.1)) fun x => by
      refine Prod.ext (funext fun h => ?_) (Prod.ext (funext fun p => ?_) (funext fun i => ?_))
      · rcases h with p | i <;> simp only [mix, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> rfl
      · simp only [mix, Sum.elim_inl]; split_ifs <;> rfl
      · simp only [mix, Sum.elim_inr]; split_ifs <;> rfl
  rw [← avg_pair fun x : (Holder G → Dig) × Keys G => F (mix x.2 x.1)]
  refine ((avg_const (unif (Holder G → Dig)) _).symm.trans (avg_pair fun x : (Holder G → Dig) × Keys G => F x.2).symm).trans ?_
  simp only [avg, unif, PMF.uniformOfFintype_apply]
  exact (e.tsum_eq _).symm
/-- Values under the keys f. -/
def plainly (f : Holder G → Dig) : (x : Prim G) → Prog (Oracle G) (Oracle.Ans G) x.Ans
  | .ora z | .side z => .ask (.inl z) .ret
  | .ask x => at' x
  | .eval u => at' (.keyed (f (.inl u.pair)) u)
  | .nonce i s => do at' (.nonce (← at' (.draw (f (.inr i)) s)) i (s.1 % 2 ^ 64))
  | .seeds i s th => do at' (.seeds (← at' (.secret (← at' (.draw (f (.inr i)) s)) i (s.1 % 2 ^ 64))) th i)
def openKeys (G : Setup) : Game Unit (Prim.Ans (G := G)) Bool :=
  .on (Oracle.law G) (((), ·) <$> sample (unif (Holder G → Dig))) (fun x f => (·, f) <$> plainly f x) fun b _ => pure b
theorem thin_run (B) : (thin G).run B () = Hop.play (((), ·) <$> sample (unif (Keys G))) thinning (fun b _ => pure b) B := by
  rw [← aside_alone (thin G).ν (Hop.play ..), alone, via_play]; rfl
theorem thin_on {Z τ : Type} {W : Z → Type} (ν : (z : Z) → PMF (W z)) (f : Prog Z W (Unit × τ)) (h : (x : Prim G) → τ → Prog Z W (x.Ans × τ)) (B) :
    (Game.on ν f h fun b _ => pure b).chance ((thin G).run B) =
      (Game.on ν (f >>= fun y => (fun K => ((), K, y.2)) <$> sample (unif (Keys G))) (Law.nest thinning h) fun b _ => pure b).chance B := by
  rw [chance_on, chance_on]
  refine congrArg (fun p => (lazy ν p (fun _ => none) true).toReal) ?_
  simp only [Hop.play, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun y => ?_)
  rw [thin_run, Hop.play]
  refine congrArg (Prog.draw _) (funext fun K => ?_)
  show Prog.serve h (Prog.serve thinning (B ()) K >>= _) y.2 >>= _ = Prog.serve _ (B ()) (K, y.2) >>= _
  rw [serve_bind', LawfulMonad.bind_assoc, serve_nest, bind_map_left]; rfl
theorem via_mapM {A Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (r : (x : Q) → Prog Q' R' (R x)) (f : A → Prog Q R α) (l : List A) :
    (l.mapM f).via r = l.mapM fun a => (f a).via r := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, Hop.via_bind, ih]; rfl
theorem via_padOf {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (r : (x : Q) → Prog Q' R' (R x)) (i : Party G) (s) (f : Party G → Prog Q R Lane) :
    (padOf i s f).via r = padOf i s fun j => (f j).via r :=
  (Hop.via_map ..).trans (congrArg (_ <$> ·) ((via_mapM ..).trans (congrArg (List.mapM · _) (funext fun _ => Hop.via_map ..))))
theorem using_plain (K : Keys G) (f) (u : Keyed G) : (using' K u).via (plainly f) = at' (.keyed ((mix K f).1 u.pair) u) := by
  by_cases h : Shut u.pair
  · rw [show (mix K f).1 u.pair = _ from if_pos h, using', if_pos h]; rfl
  · rw [show (mix K f).1 u.pair = _ from if_neg h, using', if_neg h]; rfl
theorem prim_plain (K : Keys G) (f) {i : Party G} (hi : i ∉ G.corrupt) (x : Want G) :
    (x.prim i K).via (plainly f) = x.real i (fun j => (mix K f).1 (pairOf i j)) ((mix K f).2 i) := by
  have e : (mix K f).2 i = f (.inr i) := if_neg hi
  have inw (l j v) : (using' K (.mark l j i v)).via (plainly f) = at' (.keyed ((mix K f).1 (pairOf i j)) (.mark l j i v)) := by
    rw [pair_swap i j]; exact using_plain ..
  have pd (v s) : (padOf i s fun j => using' K (.pad v (pairOf i j))).via (plainly f) = padOf i s fun j => at' (.keyed ((mix K f).1 (pairOf i j)) (.pad v (pairOf i j))) :=
    (via_padOf ..).trans (congrArg (padOf i s) (funext fun j => using_plain K f (.pad v (pairOf i j))))
  cases x with
  | deposit _ v s => exact pd v s
  | padded v s | verdict v s => exact (Hop.via_map ..).trans (congrArg (_ <$> ·) (pd v s))
  | nonce | seeds => rw [e]; rfl
  | ora | hash | pub => rfl
  | runKey | tag => exact using_plain ..
  | check j th x y => exact (Hop.via_map ..).trans (congrArg (_ <$> ·) (by
      show _ = at' (.keyed ((mix K f).1 (pairOf i j)) (.echo j i th x)); rw [pair_swap i j]; exact using_plain K f (.echo j i th x)))
  | expects v j y => exact (Hop.via_map ..).trans (congrArg (_ <$> ·) (inw .view j v))
  | due v s y => exact (Hop.via_map ..).trans (congrArg (_ <$> ·) ((via_mapM ..).trans (congrArg (List.mapM · _) (funext fun j => inw .view j v))))
  | close l v s last m =>
    refine (Hop.via_bind ..).trans (congr (congrArg _ ((via_mapM ..).trans (congrArg (List.mapM · _) (funext fun j => using_plain K f (.mark l i j v)))))
      (funext fun give => (Hop.via_bind ..).trans (congr (congrArg _ ((via_mapM ..).trans (congrArg (List.mapM · _) (funext fun j => inw l j v))))
        (funext fun due => ?_))))
    cases last
    · rfl
    · exact (Hop.via_bind ..).trans (congr (congrArg _ (via_mapM ..)) rfl)
def Svc.bad : Svc G → Bool | .want i _ => i ∈ G.corrupt | _ => false
theorem serve_plainly (f : Holder G → Dig) (p : Prims G α) : p.serve (fun x f => (·, f) <$> plainly f x) f = (·, f) <$> p.via (plainly f) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    show (_ <$> plainly f x) >>= _ = _ <$> (plainly f x >>= _)
    rw [bind_map_left, _root_.map_bind]; exact congrArg _ (funext ih)
theorem nest_plainly (K : Keys G) (f) (x : Svc G) (e : ¬ x.bad) :
    Law.nest thinning (fun x f => (·, f) <$> plainly f x) x (K, f) = (fun r => (r.1, K, f)) <$> withKeys x (mix K f) := by
  cases x with
  | key p =>
    by_cases h : Shut p
    · simp only [withKeys, Law.nest, thinning, if_pos h]; rfl
    · simp only [withKeys, Law.nest, thinning, if_neg h, show (mix K f).1 p = K.1 p from if_neg h]; rfl
  | hedge i =>
    by_cases h : i ∈ G.corrupt
    · simp only [withKeys, Law.nest, thinning, if_pos h, show (mix K f).2 i = K.2 i from if_pos h]; rfl
    · simp only [withKeys, Law.nest, thinning, if_neg h]; rfl
  | want i x =>
    show _ <$> Prog.serve _ (_ <$> _) f = _ <$> _ <$> _
    rw [serve_map', serve_plainly, prim_plain K f (by simpa [Svc.bad] using e)]
    simp only [Functor.map_map]
  | ora | side | ask => rfl
theorem keeps_keys (g) (x : Svc G) (K : Keys G) : ∀ r ∈ (fixed g (withKeys x K)).support, r.2 = K := by
  have m {β} (p : Prog (Oracle G) (Oracle.Ans G) β) : ∀ r ∈ (fixed g ((·, K) <$> p)).support, r.2 = K := fun r u => by
    rw [fixed_map, PMF.mem_support_map_iff] at u
    obtain ⟨_, -, rfl⟩ := u; rfl
  cases x with
  | ora z | side z => exact m (.ask (.inl z) .ret)
  | ask | want => exact m _
  | key | hedge => exact m (pure _)
theorem first_mix (g) (F : Unit × Keys G → ℝ≥0∞) (F' : Unit × Keys G × (Holder G → Dig) → ℝ≥0∞) (h : ∀ K f, F ((), mix K f) ≤ F' ((), K, f)) :
    avg (fixed (V := Oracle.Ans G) g (((), ·) <$> sample (unif (Keys G)))) F ≤ avg (fixed (V := Oracle.Ans G) g
      ((((), ·) <$> sample (unif (Holder G → Dig))) >>= fun y => (fun K => ((), K, y.2)) <$> sample (unif (Keys G)))) F' := by
  rw [Sessions.mean_map, mean_sample, Sessions.mean_bind, Sessions.mean_map, mean_sample]
  refine (avg_mix _).trans_le (avg_le_avg fun f _ => ?_)
  rw [Sessions.mean_map, mean_sample]
  exact avg_le_avg fun K _ => h K f
theorem keyed_le (B : Caller (Svc.Ans (G := G))) (h : Law.Calls Svc.bad (B ()) 0) : (keyed G).chance B ≤ (openKeys G).chance ((thin G).run B) := by
  have := countable_oracle (G := G)
  rw [keyed, openKeys, thin_on]
  refine on_le_budget _ Svc.bad 0 (fun _ n K t => n = 0 ∧ K = mix t.1 t.2) (fun g F F' h => first_mix g F F' fun K f => h _ _ _ ⟨rfl, rfl⟩)
    (fun g n x K t F F' e h => ?_) (fun g _ a _ _ _ => le_refl (fixed g (pure a) true)) B fun _ => h
  obtain ⟨K₀, f⟩ := t
  obtain ⟨e, e'⟩ := e
  have n0 : n = 0 := by omega
  have b0 : ¬ x.bad := fun u => by rw [u] at e; cases e
  refine le_of_le_of_eq ?_ (congrArg (fun p => avg (fixed g p) F') (nest_plainly K₀ f x b0).symm)
  rw [Sessions.mean_map, ← show K = mix K₀ f from e']
  exact avg_le_avg fun r u => h r.1 r.2 _ ⟨n0, (keeps_keys g x _ r u).trans e'⟩

/-! ## The box -/
abbrev Rest (G : Setup) := Keyed G ⊕ Source
abbrev Rest.Ans (G : Setup) : Rest G → Type := Two Keyed.Ans fun _ => Dig
def restLaw (G : Setup) : (x : Rest G) → PMF (Rest.Ans G x) := laws Keyed.law fun _ => unif Dig
def mayRead : Holder G → Rest G → Prop | .inl p, .inl u => p = u.pair | .inr _, .inr _ => True | _, _ => False
abbrev Boxing (G : Setup) := Prog (Hop.Keyed.Call Dig (mayRead (G := G)) ⊕ Oracle G) (Two (Hop.Keyed.Call.Reply (Rest.Ans G) mayRead) (Oracle.Ans G))
def boxing : (x : Prim G) → Boxing G x.Ans
  | .ora z | .side z => .ask (.inr (.inl z)) .ret
  | .ask (.keyed k u) => .ask (.inl (.ask k (.inl u))) .ret
  | .ask (.draw k s) => .ask (.inl (.ask k (.inr s))) .ret
  | .ask x => .ask (.inr (.inr x)) .ret
  | .eval u => .ask (.inl (.eval (.inl u.pair) (.inl u) rfl)) .ret
  | .nonce i s => .ask (.inl (.eval (.inr i) (.inr s) trivial)) fun dr => .ask (.inr (.inr (.nonce dr i (s.1 % 2 ^ 64)))) .ret
  | .seeds i s th => .ask (.inl (.eval (.inr i) (.inr s) trivial)) fun dr => .ask (.inr (.inr (.secret dr i (s.1 % 2 ^ 64)))) fun sv =>
      .ask (.inr (.inr (.seeds sv th i))) .ret
def toKeys (G : Setup) : Common.Layer Unit (Prim.Ans (G := G)) Bool Unit (Hop.Keyed.Call.Reply (N := Dig) (Rest.Ans G) (mayRead (G := G))) Bool where
  σ := Unit
  Z := Oracle G
  V := Oracle.Ans G
  ν := Oracle.law G
  first _ := pure ((), ())
  host x s := (·, s) <$> boxing x
  last b _ := pure b
abbrev KeyCell (G : Setup) := Hop.Keyed.Cell Dig (Holder G) (Rest G)
abbrev Inside (G : Setup) : Oracle G ⊕ KeyCell G → Type := Two (Oracle.Ans G) (Hop.Keyed.Cell.Ans (Rest.Ans G))
abbrev insideLaw (G : Setup) : (z : Oracle G ⊕ KeyCell G) → PMF (Inside G z) := laws (Oracle.law G) (Hop.Keyed.Cell.law (restLaw G))
/-- The place of a call of the oracles among the cells of the box. -/
def placed : Oracle G → Oracle G ⊕ KeyCell G
  | .inr (.keyed k u) => .inr (.base k (.inl u)) | .inr (.draw k s) => .inr (.base k (.inr s)) | z => .inl z
def placedAs : (z : Oracle G) → Inside G (placed z) → Oracle.Ans G z
  | .inl _, y | .inr (.keyed ..), y | .inr (.draw ..), y | .inr (.hash _), y | .inr (.nonce ..), y | .inr (.secret ..), y | .inr (.seeds ..), y
  | .inr (.streams ..), y | .inr (.bindKey ..), y | .inr (.bindSeed ..), y | .inr (.dither ..), y | .inr (.markHash ..), y | .inr (.cover ..), y | .inr (.audit ..), y => y
def unplaced : Oracle G ⊕ KeyCell G → Option (Oracle G)
  | .inl z => some z | .inr (.base k (.inl u)) => some (.inr (.keyed k u)) | .inr (.base k (.inr s)) => some (.inr (.draw k s)) | _ => none
theorem unplaced_placed (z : Oracle G) : unplaced (placed z) = some z := by rcases z with _ | z; rfl; cases z <;> rfl
theorem placed_law (z : Oracle G) : (insideLaw G (placed z)).map (placedAs z) = Oracle.law G z := by
  rcases z with _ | z; exact PMF.map_id _; cases z <;> exact PMF.map_id _
/-- The calls of the box and of the oracles, where c reads the values under the names of handles. -/
def inside {Z : Type} {W : Z → Type} (o : (z : Oracle G) → Prog Z W (Oracle.Ans G z)) (c : Holder G → (x : Rest G) → Prog Z W (Rest.Ans G x)) :
    (x : Prim G) → Prog Z W x.Ans
  | .ora z | .side z => o (.inl z)
  | .ask x => o (.inr x)
  | .eval u => c (.inl u.pair) (.inl u)
  | .nonce i s => do o (.inr (.nonce (← c (.inr i) (.inr s)) i (s.1 % 2 ^ 64)))
  | .seeds i s th => do o (.inr (.seeds (← o (.inr (.secret (← c (.inr i) (.inr s)) i (s.1 % 2 ^ 64)))) th i))
theorem inside_via {Z Z' : Type} {W : Z → Type} {W' : Z' → Type} (o) (c) (r : (z : Z) → Prog Z' W' (W z)) (x : Prim G) :
    (inside o c x).via r = inside (fun z => (o z).via r) (fun h y => (c h y).via r) x := by
  cases x <;> simp only [inside, Hop.via_bind]
def running {Z : Type} {W : Z → Type} (h : (x : Prim G) → Prog Z W x.Ans) (B : Caller (Prim.Ans (G := G))) : Prog Z W Bool := (B ()).via h
theorem serve_const {Q Z σ : Type} {R : Q → Type} {W : Z → Type} {H : (x : Q) → σ → Prog Z W (R x × σ)} {h : (x : Q) → Prog Z W (R x)} {s : σ}
    (e : ∀ x, H x s = (·, s) <$> h x) (p : Prog Q R α) : p.serve H s = (·, s) <$> p.via h := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    show H x s >>= _ = _ <$> (h x >>= _)
    rw [e, bind_map_left, _root_.map_bind]; exact congrArg _ (funext ih)
theorem box_run {σ : Type} (s : σ) (h) (h' : (x : Prim G) → Prog _ (Inside G) x.Ans)
    (e : ∀ x, Law.nest (toKeys G).host (Hop.under (Oracle.Ans G) h) x ((), s) = (·, (), s) <$> h' x) (B : Caller (Prim.Ans (G := G))) :
    (Hop.box (V := Hop.Keyed.Cell.Ans (Rest.Ans G)) (Hop.Keyed.Cell.law (restLaw G)) s h fun _ => True).chance ((toKeys G).run B) =
      (lazy (insideLaw G) (running h' B) (fun _ => none) true).toReal := by
  rw [Hop.box, comp_on, chance_on]
  refine congrArg (fun p => (lazy (insideLaw G) p (fun _ => none) true).toReal) ?_
  show Prog.serve _ (B ()) ((), s) >>= _ = _
  erw [serve_const e (B ())]
  refine (bind_map_left ..).trans ((congrArg _ (funext fun b => ?_)).trans (bind_pure _))
  simp only [decide_true, Bool.and_true]; rfl
def spotted (z : Oracle G) : Prog _ (Inside G) (Oracle.Ans G z) := placedAs z <$> call (placed z)
theorem early_run (B : Caller (Prim.Ans (G := G))) : (Hop.Keyed.early mayRead (restLaw G)).chance ((toKeys G).run B) =
    (lazy (insideLaw G) (running (inside spotted fun h x => .ask (.inr (.name h)) fun k => .ask (.inr (.base k x)) .ret) B) (fun _ => none) true).toReal :=
  box_run _ _ _ (fun x => by rcases x with _ | _ | x | _ | _ | _; rotate_left 2; cases x <;> rfl; all_goals rfl) B
theorem late_run (B : Caller (Prim.Ans (G := G))) : (Hop.Keyed.late mayRead (restLaw G)).chance ((toKeys G).run B) =
    (lazy (insideLaw G) (running (inside spotted fun h x => .ask (.inr (.own h x)) .ret) B) (fun _ => none) true).toReal :=
  box_run _ _ _ (fun x => by rcases x with _ | _ | x | _ | _ | _; rotate_left 2; cases x <;> rfl; all_goals rfl) B

/-! ## Names drawn at the start, and private cells -/
def knowing {Z H Y : Type} {W : Z → Type} (f : H → Y) : (x : Z ⊕ H) → Prog Z W (Two W (fun _ => Y) x) | .inl z => .ask z .ret | .inr h => .ret (f h)
theorem lazy_known {Z H Y : Type} {W : Z → Type} (ν : (z : Z) → PMF (W z)) (μ : H → PMF Y) (f : H → Y) (p : Prog (Z ⊕ H) (Two W fun _ => Y) Bool) :
    ∀ (T : Tab W) (T' : Tab (Two W fun _ : H => Y)), (∀ z, T' (.inl z) = T z) → (∀ h, T' (.inr h) = some (f h)) →
      lazy (laws ν μ) p T' true ≤ lazy ν (p.via (knowing f)) T true ∧
      lazy ν (p.via (knowing f)) T true ≤ lazy (laws ν μ) p T' true := by
  induction p with
  | ret a => exact fun _ _ _ _ => ⟨le_rfl, le_rfl⟩
  | draw q k ih =>
    intro T T' a b
    exact ⟨(lazy_drawn ..).trans_le ((avg_le_avg fun y _ => (ih y T T' a b).1).trans (lazy_drawn ..).ge),
      (lazy_drawn ..).trans_le ((avg_le_avg fun y _ => (ih y T T' a b).2).trans (lazy_drawn ..).ge)⟩
  | ask x k ih =>
    intro T T' a b
    rcases x with z | h
    · have n (v) := ih v (MoulinMajority.Linking.Guess.put T z v) (MoulinMajority.Linking.Guess.put T' (.inl z) v) (fun z' => by
        by_cases c : z' = z
        · cases c; rw [put_self, put_self]
        · rw [put_ne _ _ fun u => c (Sum.inl.inj u), put_ne _ _ c]; exact a z') fun h => by rw [put_ne _ _ (by nofun)]; exact b h
      exact ⟨(both_ask (ν := laws ν μ) (ν' := ν) (z := .inl z) (z' := z) (d := 0) (fun v => v) (PMF.map_id _) (Option.map_id'.trans (a z))
          fun v => (n v).1.trans le_self_add).trans_eq (add_zero _),
        (both_ask (ν := ν) (ν' := laws ν μ) (z := z) (z' := .inl z) (d := 0) (fun v => v) (PMF.map_id _) (Option.map_id'.trans (a z).symm)
          fun v => (n v).2.trans le_self_add).trans_eq (add_zero _)⟩
    · rw [lazy_ask_some k (b h)]; exact ih (f h) T T' a b
theorem lazy_names {Z H : Type} [Fintype H] [Fintype (H → Dig)] {W : Z → Type} (ν : (z : Z) → PMF (W z)) (p : Prog (Z ⊕ H) (Two W fun _ => Dig) Bool) :
    avg (unif (H → Dig)) (fun f => lazy ν (p.via (knowing f)) (fun _ => none) true) ≤
      lazy (laws ν fun _ => unif Dig) p (fun _ => none) true := by
  have inj : Injective (Sum.inr : H → Z ⊕ H) := Sum.inr_injective
  refine le_of_le_of_eq ?_ (fill_all (ν := laws ν fun _ => unif Dig) (X := H → Dig) (Y := Dig) (e := Sum.inr) (m := fun h f => f h)
    (T := fun _ => none) (l := Finset.univ.toList) inj (fun h f => f h) (fun h f y => update f h y) (fun _ y => y) (fun _ _ => rfl) (fun _ => PMF.map_id _)
    (fun _ _ _ => update_self ..) (fun _ _ _ => by simp) (fun _ _ _ _ u => update_of_ne u ..) p (Finset.nodup_toList _) fun _ _ => rfl)
  exact avg_le_avg fun f _ => (lazy_known ν _ f p (fun _ => none) _ (fun z => puts_off fun _ _ => Sum.inr_ne_inl) fun h =>
    puts_at inj (Finset.mem_toList.2 (Finset.mem_univ h))).2
theorem running_via {Z Z' : Type} {W : Z → Type} {W' : Z' → Type} (h : (x : Prim G) → Prog Z W x.Ans) (r : (z : Z) → Prog Z' W' (W z)) (B) :
    (running h B).via r = running (fun x => (h x).via r) B := by
  unfold running
  induction B () with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact (Hop.via_bind ..).trans (congrArg _ (funext ih))
/-- The point under the name k. -/
def under' (k : Dig) : Rest G → Point G | .inl u => .keyed k u | .inr s => .draw k s
def underAs (k : Dig) : (x : Rest G) → (under' k x).Ans → Rest.Ans G x | .inl _, y => y | .inr _, y => y
abbrev Named (G : Setup) : Oracle G ⊕ Holder G → Type := Two (Oracle.Ans G) fun _ => Dig
def byName (h : Holder G) (x : Rest G) : Prog _ (Named G) (Rest.Ans G x) := .ask (.inr h) fun k => .ask (.inl (.inr (under' k x))) fun y => .ret (underAs k x y)
theorem opened_le (B : Caller (Prim.Ans (G := G))) : (openKeys G).chance B ≤ (Hop.Keyed.early mayRead (restLaw G)).chance ((toKeys G).run B) := by
  rw [early_run, openKeys, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ((lazy_drawn ..).trans_le ?_)
  let p : Prog _ (Named G) Bool := running (inside (fun z => .ask (.inl z) .ret) byName) B
  let e : Oracle G ⊕ Holder G → Oracle G ⊕ KeyCell G := Sum.elim placed fun h => .inr (.name h)
  let m : (z : Oracle G ⊕ Holder G) → Inside G (e z) → Named G z := fun | .inl z => placedAs z | .inr _ => id
  have inj : Injective e := by
    rintro (a | a) (b | b) u
    · have := congrArg unplaced u
      exact congrArg _ (Option.some.inj ((unplaced_placed a).symm.trans (this.trans (unplaced_placed b))))
    · exact absurd ((unplaced_placed a).symm.trans (congrArg unplaced u)) nofun
    · exact absurd ((unplaced_placed b).symm.trans (congrArg unplaced u.symm)) nofun
    · cases u; rfl
  have r := tools.tables.1 _ _ _ _ _ (laws (Oracle.law G) fun _ => unif Dig) (insideLaw G) e m p inj fun
    | .inl z => placed_law z | .inr _ => PMF.map_id _
  refine le_trans (avg_le_avg fun f _ => le_of_eq ?_) ((lazy_names (Oracle.law G) p).trans (le_of_eq (congrArg (fun q : PMF Bool => q true) (r.symm.trans ?_))))
  · refine congrArg (fun q => lazy (Oracle.law G) q (fun _ => none) true) ?_
    show Prog.serve _ (B ()) f >>= _ = _
    rw [serve_plainly, bind_map_left, running_via]
    refine (bind_pure _).trans (congrArg (Prog.via · (B ())) (funext fun x => ?_))
    cases x <;> rfl
  · refine congrArg (lazy (insideLaw G) · fun _ => none) ((running_via ..).trans (congrArg (running · B) (funext fun x => ?_)))
    rcases x with _ | _ | x | _ | _ | _
    all_goals rfl
abbrev Private (G : Setup) : Oracle G ⊕ Keyed G ⊕ Party G × Source → Type := Two (Oracle.Ans G) (Two Keyed.Ans fun _ => Dig)
/-- The private value of a handle at a rest that it may read. -/
def privately : Holder G → (x : Rest G) → Prog _ (Private G) (Rest.Ans G x)
  | _, .inl u => .ask (.inr (.inl u)) .ret | .inr i, .inr s => .ask (.inr (.inr (i, s))) .ret | .inl _, .inr _ => pure 0
theorem late_le' (B : Caller (Prim.Ans (G := G))) : (Hop.Keyed.late mayRead (restLaw G)).chance ((toKeys G).run B) ≤ (primed G 1).chance B := by
  rw [late_run, primed, chance_on]
  refine le_of_eq (congrArg (fun q : PMF Bool => (q true).toReal) ?_)
  let p : Prog _ (Private G) Bool := running (inside (fun z => .ask (.inl z) .ret) privately) B
  let ν : (z : Oracle G ⊕ Keyed G ⊕ Party G × Source) → PMF (Private G z) := laws (Oracle.law G) (laws Keyed.law fun _ => unif Dig)
  let e : Oracle G ⊕ Keyed G ⊕ Party G × Source → Oracle G ⊕ KeyCell G :=
    Sum.elim placed (Sum.elim (fun u => .inr (.own (.inl u.pair) (.inl u))) fun x => .inr (.own (.inr x.1) (.inr x.2)))
  let m : (z : _) → Inside G (e z) → Private G z := fun | .inl z => placedAs z | .inr (.inl _) => id | .inr (.inr _) => id
  have inj : Injective e := by
    have n (a : Oracle G) (h x) : placed a ≠ .inr (.own h x) := fun u => absurd ((unplaced_placed a).symm.trans (congrArg unplaced u)) nofun
    rintro (a | a | ⟨_, _⟩) (b | b | ⟨_, _⟩) u
    · exact congrArg _ (Option.some.inj ((unplaced_placed a).symm.trans ((congrArg unplaced u).trans (unplaced_placed b))))
    any_goals exact (n _ _ _ u).elim
    any_goals exact (n _ _ _ u.symm).elim
    · cases (Hop.Keyed.Cell.own.inj (Sum.inr.inj u)).2; rfl
    any_goals cases u
    rfl
  have r := tools.tables.1 _ _ _ _ _ ν (insideLaw G) e m p inj fun
    | .inl z => placed_law z | .inr (.inl _) => PMF.map_id _ | .inr (.inr _) => PMF.map_id _
  let e' : Oracle G ⊕ Keyed G ⊕ Party G × Source → (Cell G ⊕ Ora) ⊕ Bool × Party G × Source :=
    Sum.elim (Sum.elim (fun z => .inl (.inr z)) fun x => .inl (.inl (.base x))) (Sum.elim (fun u => .inl (.inl (cellOf u))) fun x => .inr (false, x))
  let m' : (z : _) → Wide G (e' z) → Private G z := fun
    | .inl (.inl _) => id | .inl (.inr _) => id | .inr (.inl u) => cellAs u | .inr (.inr _) => id
  have inj' : Injective e' := by
    rintro ((a | a) | (_ | _ | _ | _) | a) ((b | b) | (_ | _ | _ | _) | b) u <;> cases u <;> rfl
  have r' := tools.tables.1 _ _ _ _ _ ν (wideLaw G) e' m' p inj' fun
    | .inl (.inl _) => PMF.map_id _ | .inl (.inr _) => PMF.map_id _ | .inr (.inl u) => by cases u <;> exact PMF.map_id _
    | .inr (.inr _) => PMF.map_id _
  refine Eq.trans ?_ (r.trans (r'.symm.trans ?_))
  · refine congrArg (lazy (insideLaw G) · fun _ => none) ((running_via ..).trans (congrArg (running · B) (funext fun x => ?_))).symm
    rcases x with _ | _ | x | _ | _ | _
    all_goals rfl
  · refine congrArg (lazy (wideLaw G) · fun _ => none) ((running_via ..).trans ?_)
    show _ = Prog.serve _ (B ()) () >>= _
    rw [serve_const (h := fun x => (inside (fun z => .ask (.inl z) .ret) privately x).via fun z => m' z <$> call (e' z)) (fun x => by cases x <;> rfl), bind_map_left]
    exact (bind_pure _).symm
end MoulinHelped.Sealed.OnBytes
