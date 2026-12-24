import Cost.Proof.Range.ListLate
/-! # The forger of an identity key in the game with digests -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
namespace Cost.Range.Lists
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open RangeKeys.Sampler (Blocks dealing)
open RangeKeys.Hashed (Book Name Start Members Front Cut Bits)
open RangeKeys.Lists (Turn Listing bareDealing blank)
open Cost.Nilas (size_fn size_nat ex_then drawn_made world_made code_pair code_of_sized sized_of_code)
section
variable {G : Setting} {B : Book G} {X : Full.Dealing G} {Q Q' τ σ σ' α : Type} {R : Q → Type} {R' : Q' → Type}
theorem serve_sim {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → σ' → Prog Q' R' (R x × σ')} {π : σ → σ'} (e : ∀ x s, (fun r => (r.1, π r.2)) <$> h x s = h' x (π s))
    (p : Prog Q R α) : ∀ s, (fun r => (r.1, π r.2)) <$> p.serve h s = p.serve h' (π s) := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw l k ih => exact fun s => congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    intro s
    change _ <$> (h x s >>= fun r => (k r.1).serve h r.2) = h' x (π s) >>= fun r => (k r.1).serve h' r.2
    rw [← e, bind_map_left, _root_.map_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
theorem host_front (a : Rho × Mat) (H : (z : Hashed.Point B X ⊕ Fin B.n × Bytes) → τ → Prog Q R (Hashed.Below B X z × τ)) (K : Kit B X Q R τ)
    (hn : ∀ x T, H (.inl (.inr x)) T = (·, T) <$> K.nm x) (hs : ∀ j m T, H (.inr (j, m)) T = (·, T) <$> K.sg j m)
    (h₀ : ∀ x T, H (.inl (.inl (.h x))) T = (·, T) <$> K.ask (.hash x)) (h₁ : ∀ e op T, H (.inl (.inl (.g e op))) T = (·, T) <$> K.ask (.commit e op))
    (h₂ : ∀ e op T, H (.inl (.inl (.draw e op))) T = (·, T) <$> K.ask (.draw e op)) (h₃ : ∀ x, K.ask (.name x) = K.nm x)
    (ht : ∀ κ S t s T, K.turn κ S t s T = (Hashed.lots ((Full.host a (fun _ => ()) (t.move κ) s).via (RangeKeys.Lists.common (B.inner κ S)))).serve H T)
    (x : Hashed.Move B X) (s : Hashed.State B × τ) : (fun r => (r.1, r.2.1.toFront, r.2.1.steps, r.2.2)) <$> ((fun r => (r.1.1, r.1.2, r.2)) <$> (Hashed.host a x s.1).serve H s.2) =
      front K x (s.1.toFront, s.1.steps, s.2) := by
  have nm (x T) : (Hashed.named (X := X) x).serve H T = (·, T) <$> K.nm x := (Common.serve_call ..).trans (hn x T)
  have sg (u j x pk terms o T) : (Hashed.signs (fun y => Hashed.named (X := X) (.list y)) (fun j m => call (Sum.inr (j, m))) u j x pk terms o).serve H T =
      (·, T) <$> Hashed.signs (fun y => K.nm (.list y)) K.sg u j x pk terms o := by
    simp only [Hashed.signs, Common.serve_seq, nm, bind_map_left, Common.serve_map, Common.serve_call, hs, Functor.map_map, _root_.map_bind]
  have rd (z T) : (Hashed.lots (B := B) (Full.read z)).serve H T = H (.inl (.inl z)) T := (congrArg (Prog.serve H · T) (Common.via_call ..)).trans (Common.serve_call ..)
  rw [Functor.map_map]
  cases x
  case «open» => simp only [Hashed.host, front, Common.serve_seq, nm, bind_map_left, _root_.map_bind]; rfl
  case turn κ S t =>
    simp only [Hashed.host, front]; split_ifs
    · simp only [Common.serve_map, Functor.map_map, ht]
    · rfl
  case vouch κ i pk =>
    simp only [Hashed.host, front]
    cases (s.1.opened κ).bind fun x => (x.1.1 i).map (x, ·)
    · rfl
    · simp only [vouching]; split_ifs
      · simp only [Common.serve_map, Functor.map_map, sg]
      · rfl
  case other =>
    simp only [Hashed.host, front]; split_ifs
    · simp only [Common.serve_map, Functor.map_map, sg]
    · rfl
  case sign =>
    simp only [Hashed.host, front]; split_ifs
    · simp only [Common.serve_map, Functor.map_map, Common.serve_call, hs]
    · rfl
  all_goals simp only [Hashed.host, front, Common.serve_map, Functor.map_map, rd, nm, h₀, h₁, h₂, h₃]
theorem kept_via {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (f : (x : Q) → Prog Q' R' (R x)) (z T) : (keptAt ν z T).via f = keptAt ν z T := by
  unfold keptAt; cases T z <;> rfl
theorem tidy_out (f : Hashed.Forgery B) (d i) : (B.str d (tidy f).pk (tidy f).terms, (tidy f).vouches i) = (B.str d f.pk f.terms, f.vouches i) := by unfold tidy; split_ifs <;> rfl
/-- The place of the identity `j` on the card, or 0. -/
def seatOf (j : Fin B.n) (f : Hashed.Forgery B) : Fin G.D := if e : ∃ i, f.L.1 (f.who i) = some j then e.choose else 0
def CoinAt : Hashed.Point B X → Prop | .inl z => Coin z | .inr _ => False
def keyAt : Hashed.Point B X → Val | .inl z => code z | .inr x => code x
end
variable {P : Pool}
abbrev Drawn (P : Pool) := (z : Hashed.Point P.B P.X) → Option z.Ans
def sent (P : Pool) : Sent (Hashed.Point.law (B := P.B) (X := P.X)) (Most.law (P := P)) :=
  ⟨fun | .inl (.g e op) => some ⟨.more (.side (.g e op)), rfl⟩ | .inl (.draw e σ) => some ⟨.more (.draw e σ), rfl⟩ | .inr x => some ⟨.name x, rfl⟩ | _ => none,
    by rintro ((_ | _ | _ | _ | _ | _) | _) ((_ | _ | _ | _ | _ | _) | _) _ ⟨⟩ _ ⟨⟩ e <;> cases e <;> rfl, by rintro ((_ | _ | _ | _ | _ | _) | _) _ ⟨⟩ <;> exact PMF.map_id _⟩
def low (z : Bytes ⊕ Most P) : Prog _ (Signs P) (Plain P z) := call (R := Signs P) (.inl z)
def signAt (j : Fin P.size) (k : Ring P) (i : Fin P.size) (m : Bytes) : Prog _ (Signs P) (Option Sig) :=
  if i = j then call (R := Signs P) (.inr m) else ((stock P.L).sign (k i).2 m).via fun x => low (.inl x)
/-- The calls of the game's host, with the coins kept. -/
def under' (j : Fin P.size) (k : Ring P) : (z : Hashed.Point P.B P.X ⊕ Fin P.size × Bytes) → Drawn P → Prog _ (Signs P) (Hashed.Below P.B P.X z × Drawn P)
  | .inl (.inl (.h x)), T => (·, T) <$> low (.inl x) | .inl (.inl (.g e op)), T => (·, T) <$> low (.inr (.more (.side (.g e op))))
  | .inl (.inl (.draw e σ)), T => (·, T) <$> low (.inr (.more (.draw e σ))) | .inl (.inr x), T => (·, T) <$> low (.inr (.name x))
  | .inl z, T => keptAt Hashed.Point.law z T | .inr y, T => (·, T) <$> signAt j k y.1 y.2
def inside (j : Fin P.size) (k : Ring P) (κ : Fin P.G.U) (S : Finset (Party P.G)) (z : Full.Point (P.B.inner κ S).on (RangeKeys.Lists.dealing (bareDealing P.X) (P.B.inner κ S)))
    (T : Drawn P) : Prog _ (Signs P) (z.Ans × Drawn P) := (Hashed.lots (RangeKeys.Lists.common (P.B.inner κ S) z)).serve (under' j k) T
def forgerKit (j : Fin P.size) (a : Rho × Mat) (k : Ring P) : Kit P.B P.X _ (Signs P) (Drawn P) where
  ask := Hashed.onCalls (fun x => low (.inl x)) (fun e op => low (.inr (.more (.side (.g e op))))) (fun e σ => low (.inr (.more (.draw e σ)))) fun x => low (.inr (.name x))
  nm x := low (.inr (.name x))
  sg := signAt j k
  turn κ S t s T := (Full.host a (fun _ => ()) (t.move κ) s).serve (inside j k κ S) T
def swapped (j : Fin P.size) (pk : Instance) (k : Ring P) : Ring P := update k j (pk, (k j).2)
def forgerPlays (j : Fin P.size) (W : ℕ) : Plays ((Rho × Mat) × (Fin P.B.n → P.G.Γ.PK)) (Hashed.Move P.B P.X) Hashed.Move.Reply (Hashed.Forgery P.B) Instance _ (Signs P) (Bytes × Sig) where
  σ := ((Rho × Mat) × Ring P) × Seat P.B (Drawn P)
  first pk := sample (unif (Rho × Mat)) >>= fun a => (fun k => ((a, fun i => (swapped j pk k i).1), (a, swapped j pk k), ⟨fun _ => none, []⟩, fun _ => (.empty, ∅), fun _ => none)) <$>
    each P.size fun _ => (stock P.L).keygen.via fun x => low (.inl x)
  host x s := (fun y => (y.1, s.1, y.2)) <$> front (forgerKit j s.1.1 s.1.2) x s.2
  last f _ := (fun d : Dig => (P.B.str d f.pk f.terms, f.vouches (seatOf j (tidy f)))) <$> low (.inr (.name (.list (.inl (tidy f).L))))
  S s w := ∃ wa fix, world s.1.1 wa ∧ table keyPair s.1.2 fix ∧ seat W wa fix (keptBy CoinAt keyAt) s.2 w
instance : ∀ z : Most P, Countable z.Ans := fun | .more (.side z) => by cases z <;> infer_instance | .more (.draw ..) | .name _ | .first _ | .pad .. => inferInstance
theorem euf_congr {L : ℕ} {B B' : Instance → Prog (Bytes ⊕ Bytes) (Two (fun _ => Out) fun _ => Option Sig) (Bytes × Sig)} (h : ∀ pk, Ladder.Same (B pk) (B' pk)) :
    (stock L).euf World.rom.env B = (stock L).euf World.rom.env B' := Ladder.Same.pr (.right _ fun k => .left (Prog.Same.serve (h _) _ _) _) _
abbrev Up (P : Pool) := Two (Two (fun _ : Bytes => Out) fun _ : Bytes => Option Sig) (Hashed.Point.Ans (B := P.B) (X := P.X))
theorem forger_key (j : Fin P.size) (W : ℕ) (A : Hashed.Adversary P.B P.X) (route : (z : Hashed.Point P.B P.X) → Prog _ (Up P) z.Ans)
    (G : Ring P → (z : Hashed.Point P.B P.X ⊕ Fin P.size × Bytes) → Prog _ (Up P) (Hashed.Below P.B P.X z))
    (r₀ : ∀ x, route (.inl (.h x)) = call (R := Up P) (Sum.inl (Sum.inl x))) (r₁ : ∀ z, (∀ x, z ≠ .inl (.h x)) → route z = call (R := Up P) (Sum.inr z)) (g₀ : ∀ k z, G k (.inl z) = route z)
    (g₁ : ∀ k i m, G k (.inr (i, m)) = if i = j then call (R := Up P) (Sum.inl (Sum.inr m)) else (Hashed.onH ((stock P.L).sign (k i).2 m)).via route) :
    (stock P.L).euf World.rom.env (fun pk => aside Hashed.Point.law do
      let a ← sample (unif (Rho × Mat)); let k ← (each P.size fun _ => Hashed.onH (stock P.L).keygen).via route
      let y ← ((tidied A (a, update (fun i => (k i).1) j pk)).serve (Hashed.host a) .empty).via (G k)
      let d : Dig ← route (.inr (.list (.inl y.1.L)))
      pure (P.B.str d y.1.pk y.1.terms, y.1.vouches (seatOf j y.1))) = (World.romWith (Most.law (P := P))).euf65 false P.L ((forgerPlays j W).run A) := by
  have hash {β : Type} (p : Common.P β) (T) : (((Hashed.onH p).via route).serve (sent P).held T).via mingled = (·, T) <$> p.via fun x => low (.inl x) := by
    rw [Common.via_serve, Hashed.onH, Common.via_via]
    exact still_served (fun x => (congrArg (Prog.serve _ · T) ((Common.via_call ..).trans (r₀ x))).trans ((Common.serve_call ..).trans rfl)) p
  have e (pk k z T) : ((G k z).serve (sent P).held T).via mingled = under' j (swapped j pk k) z T := by
    rcases z with z | ⟨i, m⟩
    · rw [g₀]
      rcases z with (x | _ | _ | z | z | ⟨κ, i⟩) | _
      · rw [r₀]; rfl
      · rw [r₁ (.inl (.g _ _)) nofun]; rfl
      · rw [r₁ (.inl (.draw _ _)) nofun]; rfl
      · rw [r₁ (.inl (.seed z)) nofun]; exact (congrArg (Prog.via mingled) (Common.serve_call ..)).trans (kept_via ..)
      · rw [r₁ (.inl (.coef z)) nofun]; exact (congrArg (Prog.via mingled) (Common.serve_call ..)).trans (kept_via ..)
      · rw [r₁ (.inl (.mask κ i)) nofun]; exact (congrArg (Prog.via mingled) (Common.serve_call ..)).trans (kept_via ..)
      · rw [r₁ (.inr _) nofun]; rfl
    · rw [g₁]
      by_cases u : i = j
      · simp only [under', signAt, if_pos u]; rfl
      · simp only [under', signAt, if_neg u, swapped, update_of_ne u]; exact hash _ T
  refine (euf_congr fun pk => (sent P).aside _).trans ((euf_mingled P.L _).trans (congrArg _ (funext fun pk => ?_)))
  have chain {β γ : Type} (p : Prog _ (Up P) β) (f : β → Prog _ (Up P) γ) (T) : ((p >>= f).serve (sent P).held T).via mingled =
      (p.serve (sent P).held T).via mingled >>= fun r => ((f r.1).serve (sent P).held r.2).via mingled := (congrArg _ (Common.serve_seq ..)).trans (Common.via_bind ..)
  refine (Common.via_map ..).trans (congrArg (Prog.draw _) (funext fun a => ?_))
  change Prod.fst <$> Prog.via mingled (Prog.serve _ (Prog.via route (each _ _) >>= _) _) = (_ <$> each _ _) >>= _
  erw [chain]
  rw [show (each P.size fun _ => (stock P.L).keygen.via fun x => low (P := P) (.inl x)) = (each P.size fun _ => (stock P.L).keygen).via fun x => low (.inl x) from (Common.via_each ..).symm, show (each P.size fun _ => Hashed.onH (B := P.B) (X := P.X) (stock P.L).keygen) = Hashed.onH (each P.size fun _ => (stock P.L).keygen) from
    (Common.via_each ..).symm]
  erw [hash, bind_map_left, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun k => ?_)
  have keys : (update (fun i => (k i).1) j pk : Fin P.size → Instance) = fun i => (swapped j pk k i).1 := funext fun i => by
    by_cases u : i = j
    · subst u; exact (update_self ..).trans (congrArg Prod.fst (update_self i (pk, (k i).2) k)).symm
    · exact (update_of_ne u ..).trans (congrArg Prod.fst (update_of_ne u _ k)).symm
  have mid := serve_sim (π := fun s : Hashed.State P.B × Drawn P => ((s.1.toFront, s.1.steps, s.2) : Seat P.B (Drawn P))) (h' := front (forgerKit j a (swapped j pk k)))
    (h := fun x s => (fun r => (r.1.1, r.1.2, r.2)) <$> (Hashed.host a x s.1).serve (under' j (swapped j pk k)) s.2) (host_front a (under' j (swapped j pk k)) (forgerKit j a (swapped j pk k))
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) fun κ S t s T =>
      ((congrArg (Prog.serve _ · T) (Common.via_via ..)).trans (Common.serve_via ..)).symm) (A (a, update (fun i => (k i).1) j pk)) (Hashed.State.empty, (fun _ => none : Drawn P))
  have nest {β : Type} (p : Prog _ (Hashed.Move.Reply (B := P.B) (X := P.X)) β) : ∀ s T, p.serve (fun x (s : Hashed.State P.B × Drawn P) => (fun r => (r.1.1, r.1.2, r.2)) <$>
      (Hashed.host a x s.1).serve (under' j (swapped j pk k)) s.2) (s, T) = (fun r => (r.1.1, r.1.2, r.2)) <$> (p.serve (Hashed.host a) s).serve (under' j (swapped j pk k)) T := by
    induction p with
    | ret => exact fun _ _ => rfl
    | draw _ _ ih => exact fun s T => congrArg _ (funext fun b => ih b s T)
    | ask x f ih =>
      intro s T
      change (_ <$> _) >>= _ = _ <$> (Hashed.host a x s >>= fun r => (f r.1).serve (Hashed.host a) r.2).serve _ T
      erw [Common.serve_seq, bind_map_left, _root_.map_bind]; exact congrArg _ (funext fun r => ih _ _ _)
  rw [nest] at mid
  have low' : ((((A (a, update (fun i => (k i).1) j pk)).serve (Hashed.host a) .empty).via (G k)).serve (sent P).held fun _ => none).via mingled =
      ((A (a, update (fun i => (k i).1) j pk)).serve (Hashed.host a) .empty).serve (under' j (swapped j pk k)) fun _ => none :=
    (congrArg _ (Common.serve_via ..)).trans ((Common.via_serve ..).trans (congrArg (Prog.serve · _ _) (funext fun z => funext (e pk k z))))
  refine .trans ?_ (congrArg (· >>= _) ((congrArg _ mid).trans ((serve_fixed (fun u : (Rho × Mat) × Ring P => front (forgerKit j u.1 u.2)) (a, swapped j pk k) _ _).symm.trans
    (congrArg (fun z => Prog.serve _ (A (a, z)) _) keys))))
  erw [tidied, Common.serve_map, Common.via_map, bind_map_left, chain, low', _root_.map_bind, bind_map_left, bind_map_left, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  rw [r₁ (.inr (.list (.inl (tidy r.1.1).L))) fun _ h => nomatch h]
  exact congrArg (Prog.ask _) (funext fun d => congrArg Prog.ret (tidy_out r.1.1 d _))
theorem forger_law (j : Fin P.size) (W : ℕ) (A : Hashed.Adversary P.B P.X) :
    (stock P.L).euf World.rom.env (Hashed.toEuf (tidied A) j) = (World.romWith (Most.law (P := P))).euf65 false P.L ((forgerPlays j W).run A) :=
  forger_key j W A _ _ (fun _ => rfl) (by rintro ((_ | _ | _ | _ | _ | _) | _) h <;> first | rfl | exact absurd rfl (h _)) (fun _ _ => rfl) fun _ _ _ => rfl

/-! ## The code -/
variable {g : ℕ} {ζ : ℕ → ℕ}
abbrev Wire (P : Pool) (g : ℕ) (ζ : ℕ → ℕ) := wireAt (2 ^ 21) (Signs P) g (signed g ζ)
theorem ask_sign (y : (Bytes ⊕ Most P) ⊕ Bytes) : Ex lib 0 (Wire P g ζ) (code y) (call (R := Signs P) y) (sized (2 ^ 21)) .ask ((code y).size + toll g (code y).size + signed g ζ (code y)) :=
  ⟨Sim.ask (J := Wire P g ζ) (x := y) rfl fun r u hu => Sim.ret ⟨hu, by change (code y).size + (0 + (toll g (code y).size + signed g ζ (code y))) ≤ _; omega⟩⟩
theorem low_ex (z : Bytes ⊕ Most P) {j : ℕ} (hj : j < 4) (v t : Val) (e : code z = if j = 0 then pair (num 0) v else pair (num 1) (pair (num (if j = 1 then 1 else j + 1)) v)) :
    Ex lib 0 (Wire P g ζ) (pair (pair (num j) v) t) (low z) (sized (2 ^ 21)) forgerAns (v.size + toll g (v.size + 12) + longest g (code z) + 100) := by
  let y := pair (pair (num j) v) t
  have s := Nat.size_le.2 (show j < 2 ^ 2 from hj)
  have a : Ev lib y j (sized 3) (.comp .fst .fst) 3 := ⟨_, _, rfl, ⟨rfl, Nat.succ_le_succ s⟩, le_rfl⟩
  have one : Ev lib y 1 (sized 2) (.num 1) 2 := ev_num 1 1 (by decide)
  have b : Ev lib y () (fun _ w => w = num (if j = 1 then 1 else j + 1)) _ _ := (ev_same (p := j = 1) a one ⟨code_inj, congrArg _⟩).branch (m'' := 20) (fun _ => test_zero)
    (fun u => one.as fun _ p => p.1.trans (by rw [if_pos u]; rfl)) fun u => ((inferInstance : Ev lib y (j + 1) _ _ _).as fun _ p => p.1.trans (by rw [if_neg u]; rfl)).le (by decide)
  have c : Ev lib y () (fun _ w => w = code z) _ _ := a.branch (p := j ≠ 0) (m'' := 1) (fun _ p => by rw [p.1]; simp [code])
    (fun u => (one.two (b.two (rd (x := ()) (r := fun _ w => w = v) (.comp .snd .fst) 3 rfl))).as fun _ ⟨_, _, e₁, p, _, _, e₂, p', p''⟩ => by
      rw [e, if_neg u, e₁, e₂, p.1, p', p'']; rfl) fun u => rd (w := pair (num j) v) .fst 1 (by have u := not_not.1 u; rw [e, if_pos u, u])
  have l : (code z).size ≤ v.size + 10 := by
    rw [e]; split_ifs <;> simp only [Val.size, Nat.size_zero, Nat.size_one]; · omega
    · omega
    · have := Nat.size_le.2 (show j + 1 < 2 ^ 3 by omega); omega
  refine (Ex.from ((rd (E := lib) (v := y) (x := ()) (r := fun _ w => w = num 0) (.num 0) 1 rfl).two c) fun _ ⟨_, _, e, p, p'⟩ => by
    subst e p p'; exact ask_sign (.inl z)).mono (fun _ _ => id) ?_
  have := toll_mono g (show 1 + (code z).size + 1 ≤ v.size + 12 by omega)
  change _ + (1 + (code z).size + 1 + toll g (1 + (code z).size + 1) + signed g ζ (pair (num 0) (code z))) + 1 ≤ _
  rw [signed, if_neg (by simp [Val.fst])]; change _ + (_ + _ + longest g (code z)) + 1 ≤ _; norm_num; omega
theorem toll_twice' (g n : ℕ) : toll g (n + 16) + n + 3000 ≤ toll (2 * g + 2 ^ 11) n := by
  have := Nat.mul_le_mul_left g (show (n + 16) / 1088 + 2 ≤ 2 * (n / 1088 + 2) by omega)
  simp only [toll, Nat.add_mul (2 * g), Nat.mul_assoc 2 g, Nat.mul_left_comm g 2] at *; omega
theorem fee_price {γ γ' : ℕ} (L W : ℕ) (e : γ ≤ γ') : signFee γ L W ≤ signFee γ' L W := by
  have t (n : ℕ) : toll γ n ≤ toll γ' n := Nat.mul_le_mul_right _ e
  have := t (W + 2 ^ 15); have := Nat.mul_le_mul_left L (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (t (2 ^ 13))) (2 ^ 30))
  unfold signFee; omega
theorem forger_fits {N Λ φ W a a' s s' z : ℕ} (h : a ≤ a') (h' : s ≤ s') : 2 * (a + W + 2 ^ 11) + (s + z + 300) + (N * Λ * (φ + 2 ^ 33) + Λ * (φ + 2 ^ 37) + 2 ^ 8 * (φ + 2 ^ 33) +
    4 * a' + 2 ^ 42 + 2 ^ 12 * W + 100) + 2 ^ 25 + 2 ^ 6 * W ≤ (N + 2) * Λ * (φ + 2 ^ 34) + Λ * 2 ^ 37 + 2 ^ 8 * φ + 2 ^ 44 + s' + 2 ^ 4 * a' + 2 ^ 13 * W + z := by
  have e₁ : (N + 2) * Λ * (φ + 2 ^ 34) = N * Λ * φ + N * Λ * 2 ^ 34 + 2 * (Λ * φ) + Λ * 2 ^ 35 := by ring
  rw [e₁, Nat.mul_add (N * Λ), Nat.mul_add Λ]; omega
theorem turn_fits {N Λ φ W a a' : ℕ} (h : a ≤ a') : N * Λ * (φ + 2 * 2 ^ 26 + 2 ^ 32 + 2 ^ 27) + Λ * (φ + 2 * 2 ^ 26 + 2 ^ 32 + 2 ^ 36) + 2 ^ 8 * (φ + 2 * 2 ^ 26 + 2 ^ 32) + 4 * a +
    2 ^ 42 + 2 ^ 12 * W + 0 + 1 + 25 + 1 ≤ N * Λ * (φ + 2 ^ 33) + Λ * (φ + 2 ^ 37) + 2 ^ 8 * (φ + 2 ^ 33) + 4 * a' + 2 ^ 42 + 2 ^ 12 * W + 100 := by
  simp only [Nat.mul_add]; omega
theorem longest_h (x : Bytes) : longest g (code (.inl x : Bytes ⊕ Most P)) = 0 := (if_neg (show ¬ 4 ≤ 0 by decide)).trans ((if_neg fun u => absurd (num.inj u.1) (by decide)).trans (long_h _))
theorem longest_g (e op) : longest g (code (.inr (.more (.side (.g e op))) : Bytes ⊕ Most P)) ≤ 61 * g :=
  (if_neg (show ¬ 4 ≤ 1 by decide)).trans_le ((if_neg fun u => absurd (num.inj u.2) (by simp)).trans_le (long_le _))
theorem longest_draw (e σ) : longest g (code (.inr (.more (.draw e σ)) : Bytes ⊕ Most P)) = 1480 * g := (if_neg (show ¬ 4 ≤ 3 by decide)).trans (if_pos ⟨rfl, rfl⟩)
theorem longest_name (x) : longest g (code (.inr (.name x) : Bytes ⊕ Most P)) = 0 := if_pos (le_refl 4)
variable [h : Sound P]
theorem size_lot (e : Label P.inner.G) (op : Fin 17 → Fq) : (code (e, op)).size ≤ 970 := by
  have := Seeds.size_label (V := P.inner) e; have := op_size op; change (code e).size + (code op).size + 1 ≤ _; omega
abbrev bottom (d : Code) : Code := .ite (ap .sub (.comp .fst .fst) (.num 2)) (keepCode d) (.pair forgerAns .snd)
theorem bottom_hosts (j : Fin P.size) (k : Ring P) (κ S) : Hosts lib 0 (fullPort (P.at κ S).G (dealing (P.at κ S).G P.r P.k) (2 * g + 2 ^ 11) (64 * g + 2 ^ 12) (1483 * g + 2 ^ 12) (2 ^ 26))
    (Wire P g ζ) (fun i T t => i = 0 ∧ keptBy CoinAt keyAt T t) (inside j k κ S) (bottom (coinCode P)) where
  pass _ _ _ e := nomatch e
  call x v T t i e hs := by
    obtain rfl : v = code x := Sum.inl.inj e
    obtain ⟨rfl, hs⟩ := hs
    have cut (a : ℕ) (v : Val) : run lib (ap .sub (.comp .fst .fst) (.num 2)) (pair (pair (num a) v) t) = pure (num (a - 2), 3 + (Nat.size 2 + 1) + 1 + (a.size + Nat.size 2 + 1) + 1) := rfl
    have s2 : Nat.size 2 = 2 := by decide
    have pass (z : Bytes ⊕ Most P) {a : ℕ} (ha : a < 3) (v : Val) e := ex_zero (t := keepCode (coinCode P)) ((cut a v).trans (by rw [show a - 2 = 0 by omega]))
      (ex_still (S := keptBy CoinAt keyAt) (low_ex (g := g) (ζ := ζ) z (j := a) (by omega) v t e) hs)
    have keep (z : Full.Point (RangeKeys.Lists.bare P.G) (bareDealing P.X)) (hz : Coin z) (a : ℕ) (v : Val) (e : code z = pair (num (a + 3)) v) (ha : a < 3) :
        Ex lib 0 (Wire P g ζ) (pair (code z) t) (keptAt Hashed.Point.law (.inl z) T) (both asCode (keptBy CoinAt keyAt)) (bottom (coinCode P)) (2 ^ 26 - 2 ^ 12) := by
      have one := keep_ex (J := Wire P g ζ) (ν := Hashed.Point.law) (p := CoinAt) (key := keyAt) (z := .inl z) (by
        rintro (z | z) (y | y) a b e <;> first | exact a.elim | exact b.elim | exact congrArg _ (coin_inj z y a b e)) hz
        (coin_size (G := RangeKeys.Lists.bare P.G) (size_name (G := P.G) (B := P.B)) (Plainly.N (G := P.G) P.B) h.out.1.2.2.2.2.2.1 z hz)
        ((coin_made P.G.f P.k (few (B := P.B)) h.out.2.2.1).spec (RangeKeys.Lists.bare P.G) (bareDealing P.X) rfl rfl _ _ _ z hz) hs
      have := Nat.size_le.2 (show a + 3 < 2 ^ 3 by omega)
      exact (ex_pos (e := .pair forgerAns .snd) (e ▸ cut (a + 3) v) (by simp) one).mono (fun _ _ => id) (by omega)
    rcases x with x | ⟨l, op⟩ | ⟨l, op⟩ | l | l | ⟨κ', i⟩
    · refine (pass (.inl x) (a := 0) (by decide) (code x) rfl).out.mono fun r u n ⟨a, b⟩ => ⟨a.1.1, 0, ⟨rfl, a.2⟩, ?_⟩
      have := toll_twice' g (code (0, x)).size; have := toll_mono g (show (code x).size + 12 ≤ (code (0, x)).size + 16 by change _ ≤ 1 + (code x).size + 1 + 16; omega)
      have : (code x).size ≤ (code (0, x)).size := by change _ ≤ 1 + (code x).size + 1; omega
      rw [longest_h, Nat.size_zero] at b; simp only [fullPort, twice] at *; omega
    · refine (pass (.inr (.more (.side (.g l op)))) (a := 1) (by decide) (code (l, op)) rfl).out.mono fun r u n ⟨a, b⟩ => ⟨a.1.1, 0, ⟨rfl, a.2⟩, ?_⟩
      have := size_lot (P := P) l op; have := longest_g (P := P) (g := g) l op
      rw [toll_short (by omega), Nat.size_one] at b; simp only [fullPort]; omega
    · refine (pass (.inr (.more (.draw l op))) (a := 2) (by decide) (code (l, op)) rfl).out.mono fun r u n ⟨a, b⟩ => ⟨a.1.1, 0, ⟨rfl, a.2⟩, ?_⟩
      have := size_lot (P := P) l op
      rw [toll_short (by omega), longest_draw] at b; simp only [fullPort]; omega
    · refine (congrArg (Sim 0 _ _ · _) (show inside j k κ S (.seed l) T = keptAt Hashed.Point.law (.inl (.seed l)) T from
        (congrArg (Prog.serve _ · T) (Common.via_call ..)).trans (Common.serve_call ..))).mpr ?_
      exact (keep (.seed l) trivial 0 _ rfl (by decide)).out.mono fun r u n ⟨a, b⟩ => ⟨a.1, 0, ⟨rfl, a.2⟩, by simp only [fullPort]; omega⟩
    · refine (congrArg (Sim 0 _ _ · _) (show inside j k κ S (.coef l) T = keptAt Hashed.Point.law (.inl (.coef l)) T from
        (congrArg (Prog.serve _ · T) (Common.via_call ..)).trans (Common.serve_call ..))).mpr ?_
      exact (keep (.coef l) trivial 1 _ rfl (by decide)).out.mono fun r u n ⟨a, b⟩ => ⟨a.1, 0, ⟨rfl, a.2⟩, by simp only [fullPort]; omega⟩
    · refine (congrArg (Sim 0 _ _ · _) (show inside j k κ S (.mask κ' i) T = keptAt Hashed.Point.law (.inl (.mask κ' i)) T from
        (congrArg (Prog.serve _ · T) (Common.via_call ..)).trans (Common.serve_call ..))).mpr ?_
      exact (keep (.mask κ' i) trivial 2 _ rfl (by decide)).out.mono fun r u n ⟨a, b⟩ => ⟨a.1, 0, ⟨rfl, a.2⟩, by simp only [fullPort]; omega⟩
omit h in
theorem raised_vias (t : Val) : Vias lib 0 (bare (twice g)).port (Wire P g ζ) t (byH (fun x => low (.inl x)) _) (.comp tagged .snd) := Vias.of (fun _ _ => nofun) fun x w e => by
  obtain rfl : w = code x := Sum.inl.inj e
  obtain x | x := x
  · refine ⟨_, (((ask_sign (.inl (.inl x))).after (c' := .pair (.num 0) .id) (k := 3) rfl).after (c' := .snd) (k := 1) rfl).mono (fun _ _ u => u.1) le_rfl, ?_⟩
    have := toll_twice' g (code (0, x)).size; have := toll_mono g (show 1 + (code (0, x)).size + 1 ≤ (code (0, x)).size + 16 by omega)
    change 1 + (code (0, x)).size + 1 + toll g (1 + (code (0, x)).size + 1) + signed g ζ (pair (num 0) (code (.inl x : Bytes ⊕ Most P))) + 3 + 1 + 1 + 1 + 7 ≤ (bare (twice g)).toll (code (0, x)).size
    rw [bare_toll, signed, if_neg (by simp [Val.fst])]; change _ + longest g (code (.inl x : Bytes ⊕ Most P)) + 3 + 1 + 1 + 1 + 7 ≤ _; rw [longest_h]; simp only [twice]; omega
  · exact x.elim
theorem seat_made (j : Fin P.size) : Made 300 fun c => ∀ E (f : Hashed.Forgery P.B), (∀ a b x, f.L.1 a = some x → f.L.1 b = some x → a = b) →
    Ev E (pair (code f.L.1) (code (f.who : _ → _))) (seatOf j f) (sized 7) c 200000 := by
  have d : P.G.D ≤ 43 := Nat.succ_le_succ (few (B := P.B))
  have n := Plainly.N (G := P.G) P.B
  have sj := size_seat h.out.2.2.2.1 (some j)
  have : Sized (quote (code (some j))) 24 := ⟨(size_quote _).trans_le sj⟩
  have : Sized (.num P.G.D) 7 := sized_num' (d.trans_lt (by decide))
  have place (i : Fin P.G.D) : (code i).size ≤ 7 := size_nat (k := 6) (i.isLt.trans_le (d.trans (by decide)))
  apply Exists.intro
  refine ⟨fun E f one => ?_, ?_⟩
  · let x := seatOf j f; let y := pair (code f.L.1) (code (f.who : _ → _))
    have hx (i : Fin P.G.D) (e : f.L.1 (f.who i) = some j) : x = i := by
      have u : ∃ i, f.L.1 (f.who i) = some j := ⟨i, e⟩
      exact f.who.injective (one _ _ _ (by rw [show x = u.choose from dif_pos u]; exact u.choose_spec) e)
    let I (i : ℕ) (s : Val) : Prop := s = num (if x.val < i ∧ f.L.1 (f.who x) = some j then x.val else 0)
    have step (i) (hi : i < P.G.D) (s) (u : I i s) :=
      have a := ev_nth (E := E) (v := pair (pair y (num i)) s) (f := (f.who : _ → _)) (i := ⟨i, hi⟩) d (rd (.comp .snd (.comp .fst .fst)) 5 rfl) (rd (r := sized 7) (.comp .snd .fst) 3 ⟨rfl, place ⟨i, hi⟩⟩)
      have b := ev_nth (f := f.L.1) n (rd (.comp .fst (.comp .fst .fst)) 5 rfl) (sized_of_code a (size_fin n _))
      have t := ev_same (p := f.L.1 (f.who ⟨i, hi⟩) = some j) (sized_of_code b (size_seat h.out.2.2.2.1 _))
        (⟨_, _, run_quote E _ (code (some j)), ⟨rfl, sj⟩, sj⟩ : Ev E _ (some j) (sized 24) _ 24) ⟨code_inj, congrArg _⟩
      (Ev.branch (e := ()) (r := fun _ => I (i + 1)) (m' := 3) (m'' := 1) t (fun _ => test_zero)
        (fun e => rd (w := num i) (.comp .snd .fst) 3 (by
          change num i = num (if x.val < i + 1 ∧ f.L.1 (f.who x) = some j then x.val else 0); rw [hx _ e, if_pos ⟨Nat.lt_succ_self _, e⟩]))
        fun e => rd .snd 1 (u.trans (congrArg num (if_congr (and_congr_left fun e' => ⟨Nat.lt_succ_of_lt, fun l => lt_of_le_of_ne (Nat.le_of_lt_succ l) fun w =>
          e ((congrArg (fun z => f.L.1 (f.who z)) (Fin.ext w.symm)).trans e')⟩) rfl rfl)))).le (n := 4000) (by decide +kernel)
    exact (Ev.upToBy (N := 43) I (up_num d).ev (rd (x := ()) (r := fun _ s => s = num 0) (.num 0) 1 rfl) (fun _ e => e.trans (by simp)) step fun s u => by
      have : s = code x := u.trans (congrArg num (by
        by_cases e : f.L.1 (f.who x) = some j
        · rw [if_pos ⟨x.2, e⟩]
        · rw [if_neg fun w => e w.2, show x = 0 from dif_neg fun ⟨i, w⟩ => e (hx i w ▸ w)]; rfl))
      exact ⟨this, this ▸ place x⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
omit h in
theorem parts (f : Hashed.Forgery P.B) : (code f.L).size + (code f.terms).size + (code (α := Fin P.G.D → Sig) f.vouches).size + 3 ≤ (code f).size := by
  change _ ≤ (code f.L).size + ((code f.terms).size + (_ + (_ + ((code (α := Fin P.G.D → Sig) f.vouches).size + _ + 1) + 1) + 1) + 1) + 1; omega
abbrev signCodeAt (j : ℕ) (c : Code) : Code := .ite (ap .eq (.comp .fst .fst) (.num j)) (.comp .ask (.pair (.num 1) (.comp .snd .fst))) (byKey (viaCode c (.num 0) (.comp tagged .snd)))
theorem signAt_ex (hL : P.L < 2 ^ 16) (hζ : Monotone ζ) (j : Fin P.size) {k : Ring P} {u : Val} (hk : table keyPair k u) (i : Fin P.size) (m : Bytes) {W : ℕ} (l : (code m).size ≤ W + 17000) :
    Ex lib 0 (Wire P g ζ) (pair (code (i, m)) u) (signAt j k i m) (sized (2 ^ 21)) (signCodeAt j (signCode P.L hL).code) (signFee (twice g) P.L (W + 2 ^ 15) + ζ (W + 2 ^ 15) + 300) := by
  have s (i : Fin P.size) : (code i).size ≤ 21 := size_nat (k := 20) (i.isLt.trans_le h.out.2.2.2.1)
  have := s i; have := s j
  have test : run lib (ap .eq (.comp .fst .fst) (.num j)) (pair (code (i, m)) u) =
    pure (num (if code i = code j then 1 else 0), 3 + (code j).size + 1 + ((code i).size + (code j).size) + 1) := rfl
  by_cases b : i = j
  · rw [if_pos (congrArg code b)] at test
    rw [signAt, if_pos b]
    refine (ex_pos test (by simp) ((ask_sign (.inr m)).after (k := 6) rfl)).mono (fun _ _ => id) ?_
    have : signed g ζ (pair (num 1) (code m)) ≤ ζ (W + 2 ^ 15) := (if_pos rfl).trans_le (hζ (show 2 + (code m).size + 1 ≤ _ by omega))
    have := toll_mono g (show 2 + (code m).size + 1 ≤ W + 2 ^ 15 + 2 ^ 15 by omega)
    have : toll g (W + 2 ^ 15 + 2 ^ 15) ≤ toll (twice g) (W + 2 ^ 15 + 2 ^ 15) := Nat.mul_le_mul_right _ (by simp only [twice]; omega)
    change _ + (2 + (code m).size + 1 + toll g (2 + (code m).size + 1) + signed g ζ (pair (num 1) (code m)) + 6 + 1) + 1 ≤ _; unfold signFee; omega
  · rw [if_neg fun x => b (code_inj x)] at test
    rw [signAt, if_neg b]
    refine (congrArg (Ex _ _ _ _ · _ _ _) ((sign_on _ (twice g) P.L (k i).2 m).symm.trans (onH_by _ _))).mpr ?_
    exact (ex_zero test (key_ex hk i m (Ex.via (ct := .num 0) (n' := 1) (H := ⟨num 0, 1, rfl, le_rfl, raised_vias _⟩) (h := ((signCode P.L hL).spec _ _ _ m (hk i).2 l).mono
      (fun _ _ => id) (fee_up _ _ (show W + 17000 ≤ W + 2 ^ 15 by omega)))))).mono (fun _ _ => sized_le (by decide)) (by omega)
theorem digest_ex (x : Name P.B) (t : Val) : Ex lib 0 (Wire P g ζ) (pair (pair (num 3) (code x)) t) (low (.inr (.name x))) asCode forgerAns ((code x).size + toll g ((code x).size + 12) + 100) :=
  (low_ex (.inr (.name x)) (j := 3) (by decide) _ t rfl).mono (fun _ _ u => u.1) (by rw [longest_name])
variable (P) in
/-- On the code of an output: the code of its list, emptied if it is not sound. -/
theorem tidy_made : Made 1500 fun c => ∀ E (f : Hashed.Forgery P.B), Ev E (code f) (tidy f).L (sized ((code f).size + 300)) c 4001000 := by
  have s : (code ((fun _ => none, []) : Members P.B)).size ≤ 300 := by
    have := size_fn (f := fun _ : Fin P.G.N => (none : Option (Fin P.B.n))) (b := 1) fun _ => le_rfl; have := Plainly.N (G := P.G) P.B
    have : (code ([] : Bytes)).size = 2 := by decide
    change (code fun _ : Fin P.G.N => (none : Option (Fin P.B.n))).size + (code ([] : Bytes)).size + 1 ≤ _; omega
  have : Sized (quote (code ((fun _ => none, []) : Members P.B))) 300 := ⟨(size_quote _).trans_le s⟩
  exact ⟨_, fun E f => ((evAfter (c' := .fst) (k := 1) ((sound_code P.B).spec E f.L) rfl).branch (m' := 1) (m'' := 300) (fun _ => test_zero)
    (fun u => rd .fst 1 (by rw [tidy, if_pos u]; exact ⟨rfl, by have := parts f; change (code f.L).size ≤ _; omega⟩))
    fun u => ⟨_, _, run_quote E _ _, by rw [tidy, if_neg u]; exact ⟨rfl, s.trans (Nat.le_add_left ..)⟩, s⟩).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem forgerCert (P : Pool) [h : Sound P] (hF : FullCode P.form) : ForgerCert P := fun j => by
  have hL := h.out.1.2.2.2.2.2.2.2.2.1
  have hn : P.size < 2 ^ 32 := h.out.2.2.2.1.trans_lt (by decide)
  have sj : (code j).size ≤ 21 := size_nat (k := 20) (j.isLt.trans_le h.out.2.2.2.1)
  have : Sized (.num j.val) 21 := ⟨sj⟩
  have d : P.G.D ≤ 43 := Nat.succ_le_succ (few (B := P.B))
  let full := hF P.k h.out.2.2.1
  have : Sized full.code (2 ^ 19) := ⟨(Exists.choose_spec full).2⟩
  have : Sized forgerAns 60 := ⟨by decide⟩
  have seed : Made 1000 fun c => ∀ g ζ v, Ex lib 0 (Wire P g ζ) v (sample (unif (Rho × Mat))) world c 4000000 :=
    ⟨_, fun g ζ v => (Sim.bind_ret (sample (unif (Rho × Mat))) ▸ Ex.mapBy (f := id) (inferInstance : Ex lib 0 (Wire P g ζ) v (sample (unif (Rho × Mat))) (both (sized _) mat) _ _)
      fun a => (((⟨_, _, rfl, a.ok.1, le_rfl⟩ : Ev lib (pair v a.w) a.a.1 (sized _) (.comp .fst .snd) 3).two
        (⟨_, _, rfl, a.ok.2, le_rfl⟩ : Ev lib (pair v a.w) a.a.2 mat (.comp .snd .snd) 3).encoded).two
        (⟨_, _, rfl, a.ok.2, le_rfl⟩ : Ev lib (pair v a.w) a.a.2 mat (.comp .snd .snd) 3)).as (r' := world) fun _ ⟨_, _, e, ⟨_, _, e', x, y⟩, z⟩ => by
          subst e e'; exact ⟨by rw [x.1, y.1]; rfl, z⟩ :).mono (fun _ _ => id) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
  let cn := Code.comp forgerAns (.pair (.pair (.num 3) .id) .id)
  let cs := signCodeAt j (signCode P.L hL).code
  let ct := Code.comp (.serve full.code (bottom (coinCode P))) (.pair (.pair (.pair (.comp .fst .fst) (.comp .snd (.comp .snd .fst))) (.pair (.comp .fst .snd)
    (.comp .fst (.comp .snd .snd)))) (.comp .snd (.comp .snd .snd)))
  have : Sized cn 80 := ⟨by unfold cn; exact Sized.out.trans (by decide +kernel)⟩
  have : Sized cs 53000 := ⟨by unfold cs; exact Sized.out.trans (by decide +kernel)⟩
  have : Sized ct (2 ^ 19 + 5000) := ⟨by unfold ct; exact Sized.out.trans (by decide +kernel)⟩
  let out := Code.pair (.comp (vouch_made P.pre (Plainly.short (G := P.G) P.B)).code (.pair .snd (.pair (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst)))) (.comp .fst (.comp .snd (.comp .fst .fst))))))
    (nth (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst)))))) (.comp (seat_made j).code (.pair (.comp .fst (.comp .snd .fst))
      (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst))))))))
  let M : Reduction := ⟨.comp (.comp (.comp (start_made P).code (.pair (.comp .snd .fst)
      (ap .put .snd (.pair (.num j) (.pair (.comp .fst .fst) (.comp .snd (ap .get .snd (.num j)))))))) (.pair .id (drawn_made P.size hn).code)) (.pair .id seed.code), forgerAns,
    (front_made P.B P.X cn cs ct).code, .comp (.comp (.comp out (.pair .id (.comp cn (.pair (.num 1) (.pair (.num 0) .snd))))) (.pair .id (tidy_made P).code)) .fst⟩
  refine ⟨M, (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Sized.out Sized.out) Sized.out) (by unfold M out; exact Sized.out)).trans (by decide +kernel), rfl, fun g W =>
    ⟨forgerPlays j W, fun ζ hζ => ⟨fun pk => ?_, fun y s t hy _ => ?_, fun y s t hy hf ⟨wa, fix, h₁, h₂, h₃⟩ => ?_, fun f s t _ => ?_, fun _ _ _ => trivial⟩, fun A => (forger_law j W A).le⟩⟩
  · have fin (a : Rho × Mat) (k : Ring P) (u w) (p : world a u) (p' : table keyPair k w) : Ev lib (pair u w) ((a, fun i => (k i).1), (a, k), ⟨fun _ => none, []⟩, fun _ => (.empty, ∅), fun _ => none)
        (both (sized (roomy P)) (forgerPlays j W).S) (start_made P).code (P.size * 400 + 100) := ((start_made P).spec lib _ _ u w p p').as fun z e =>
      ⟨e.1, u, w, p, p', by rw [e.2]; exact seat_blank (T := keptBy CoinAt keyAt) (e := fun _ => none) (v := num 0) fun _ _ => get_zero _⟩
    exact (Nilas.ex_bind' (seed.spec g ζ (code pk)) fun a => Ex.mapBy ((drawn_made P.size hn).spec P.L _ _ _ _ _) fun k =>
      evAfter (k := 3 + (1 + ((code j).size + (3 + (1 + (code j).size + 1 + 2 * (code j).size + 1 + 1 + 1) + 1) + 1) + 1 + 2 * (code j).size + 1) + 1)
        (fin a.a (swapped j pk k.a) a.w (k.w.put (code j).path (pair (code pk) (k.w.get (code j).path).snd)) a.ok fun i => by
          change keyPair _ (Val.get _ (code i).path)
          rw [get_put, swapped]
          by_cases e : i = j
          · subst e
            have := k.ok i
            rw [if_pos rfl, update_self, show k.w.get (code i).path = _ from this.1]; exact ⟨rfl, this.2⟩
          · rw [if_neg fun u => e (code_inj u), update_of_ne e]; exact k.ok i) rfl).mono (fun _ _ => id) (by change _ ≤ P.size * 2 ^ 30 + 2 ^ 24; omega)
  · have fee (a : ℕ) (v : Val) {n : ℕ} (e : n ≤ if a = 0 then 0 else if a = 2 then 1480 * g else if a = 1 then 61 * g else 0) :
        v.size + toll g (v.size + 12) + n + 100 ≤ queryFees g (pair (num a) v) := by
      have := toll_mono g (show v.size + 12 ≤ (pair (num a) v).size + 16 by simp only [Val.size]; omega)
      have : v.size ≤ (pair (num a) v).size := by simp only [Val.size]; omega
      simp only [queryFees, Val.fst, num.injEq]; split_ifs at * <;> omega
    cases y <;> first | exact absurd hy Bool.false_ne_true | skip
    · exact ⟨_, (Functor.map_map ..), (low_ex (.inl _) (j := 0) (by decide) _ t rfl).mono (fun _ _ => id) (fee 0 _ (longest_h _).le)⟩
    · exact ⟨_, (Functor.map_map ..), (low_ex (.inr (.more (.side (.g _ _)))) (j := 1) (by decide) _ t rfl).mono (fun _ _ => id) (fee 1 _ (longest_g _ _))⟩
    · exact ⟨_, (Functor.map_map ..), (low_ex (.inr (.more (.draw _ _))) (j := 2) (by decide) _ t rfl).mono (fun _ _ => id) (fee 2 _ (longest_draw _ _).le)⟩
    · exact ⟨_, (Functor.map_map ..), (low_ex (.inr (.name _)) (j := 3) (by decide) _ t rfl).mono (fun _ _ => id) (fee 3 _ (longest_name _).le)⟩
  · have big : 2 ^ 21 ≤ wide P.form := by
      have := Nat.mul_le_mul (show 2 ≤ P.N + 1 from Nat.succ_le_succ h.out.1.2.1) (show 4 ≤ P.Λ + 2 from Nat.add_le_add_right h.out.2.1 2)
      change _ ≤ (P.N + 1) * (P.Λ + 2) * 2 ^ 18; omega
    obtain ⟨φ, hφ⟩ : ∃ φ, 64 * g + 2 ^ 12 + (1483 * g + 2 ^ 12) = φ := ⟨_, rfl⟩
    have H : Tools (Wire P g ζ) (forgerKit j s.1.1 s.1.2) wa fix (keptBy CoinAt keyAt) W (wide P.form) (toll g (W + 2 ^ 15) + W + 2 ^ 11)
        (signFee (twice g) P.L (W + 2 ^ 15) + ζ (W + 2 ^ 15) + 300) (fun _ => P.N * P.Λ * (φ + 2 ^ 33) + P.Λ * (φ + 2 ^ 37) + 2 ^ 8 * (φ + 2 ^ 33) +
          4 * toll (2 * g + 2 ^ 11 + 2 ^ 14) (W + 2 ^ 15) + 2 ^ 42 + 2 ^ 12 * W + 100) cn cs ct :=
      ⟨fun x l => ((digest_ex x _).after (k := 7) rfl).mono (fun _ _ => id) (by have := toll_mono g (show (code x).size + 12 ≤ W + 2 ^ 15 by omega); omega),
        fun i m l => (signAt_ex hL hζ j h₂ i m l).mono (fun _ _ => sized_le big) le_rfl,
        fun κ S t s' w e v u neat l sound p p' p'' => ((ex_served (bottom_hosts j s.1.2 κ S) (full.spec (P.at κ S) (fun _ => ()) W _ _ _ _ s.1.1 _ s' w κ t neat l (ctx_at κ S h₁ p) p')
          (k := 0) ⟨rfl, p''⟩).after (k := 25) rfl).mono (fun _ _ ⟨a, _, _, ⟨_, b⟩, _⟩ => ⟨a, b⟩) (by
            have a := turn_le (P := P) (G := (P.at κ S).G) (X := dealing (P.at κ S).G P.r P.k) t W (2 * g + 2 ^ 11) (64 * g + 2 ^ 12 + (1483 * g + 2 ^ 12) + 2 * 2 ^ 26 + 2 ^ 32)
            exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right a 0) 1) 25) 1)
              (hφ ▸ turn_fits (Nat.mul_le_mul_right _ (Nat.add_le_add_left (by decide) _))))⟩
    have one := (front_made P.B P.X cn cs ct).spec y hy hf.1 _ _ _ _ _ wa fix _ W _ _ _ _ _ t H hf.2 h₃
    refine ⟨one.out.left _ fun r z i ⟨⟨a, b⟩, c⟩ => ⟨⟨⟨sized_le ?_ a, wa, fix, h₁, h₂, b⟩, trivial, trivial⟩, ?_⟩⟩
    · change (P.N + 1) * (P.Λ + 2) * 2 ^ 18 + 3 ≤ ((P.N + 1) * (P.Λ + 2) + 2 * P.size + 1) * 2 ^ 18; omega
    · exact c.trans (hφ ▸ forger_fits (Nat.mul_le_mul_right _ (by omega)) (fee_price _ _ (Nat.le_add_right ..)))
  · have := parts f
    have one : ∀ a b x, (tidy f).L.1 a = some x → (tidy f).L.1 b = some x → a = b := by
      unfold tidy; split_ifs with u; exacts [u.2, fun _ _ _ e => nomatch e]
    have who : (tidy f).who = f.who := by unfold tidy; split_ifs <;> rfl
    have fin (w : Val) (p : sized ((code f).size + 300) (tidy f).L w) (z : Held (asCode : Rep Dig)) : Ev lib (pair (pair (code f) w) z.w)
        (P.B.str z.a f.pk f.terms, f.vouches (seatOf j (tidy f))) (sized (2 * (code f).size + 17001)) out (7000000 + 2 * (code f).size) := by
      obtain ⟨rfl, -⟩ := p
      have a := evAfter (E := lib) (v := pair (pair (code f) (code (tidy f).L)) z.w) (c' := .pair .snd (.pair (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst)))) (.comp .fst (.comp .snd (.comp .fst .fst)))))
        (k := 19) ((vouch_made P.pre (Plainly.short (G := P.G) P.B)).spec lib (code f).size z.a f.pk f.terms (by omega)) (by rw [show z.w = _ from z.ok]; rfl)
      have b := ev_nth (E := lib) (v := pair (pair (code f) (code (tidy f).L)) z.w) (f := (f.vouches : _ → Sig)) d (rd (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst)))))) 13 rfl)
        (evAfter (c' := .pair (.comp .fst (.comp .snd .fst)) (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .fst .fst)))))) (k := 17) ((seat_made j).spec lib (tidy f) one) (by rw [who]; rfl))
      have c : (code (f.vouches (seatOf j (tidy f)) : Sig)).size ≤ (code (α := Fin P.G.D → Sig) f.vouches).size := part_le (l := List.ofFn f.vouches) (List.mem_ofFn.2 ⟨_, rfl⟩)
      have e := a.bound
      exact (sized_of_code (code_pair (code_of_sized a) b) (by
        change (code (Hashed.Plain.vouch P.pre z.a f.pk f.terms)).size + (code (f.vouches (seatOf j (tidy f)) : Sig)).size + 1 ≤ _; omega)).le (by omega)
    refine ((Ex.from ((ev_id (r := fun _ w => w = code f) (x := ()) rfl).two ((tidy_made P).spec lib f)) (n' := 7000500 + toll g ((code f).size + 320) + 3 * (code f).size)
      (r' := sized (2 * (code f).size + 17001)) (p := (forgerPlays j W).last f s)
      fun _ ⟨_, w, e, a, p⟩ => by
        subst e a
        have l : (code (α := Members P.B) (tidy f).L).size ≤ (code f).size + 300 := p.1 ▸ p.2
        have : (code (.list (.inl (tidy f).L) : Name P.B)).size = (code (α := Members P.B) (tidy f).L).size + 5 :=
          (size_list _).trans (by change 1 + (code (α := Members P.B) (tidy f).L).size + 1 + 3 = _; omega)
        exact (Ex.mapBy (((digest_ex (.list (.inl (tidy f).L)) _).after (k := 7) rfl).after (c' := .pair (.num 1) (.pair (.num 0) .snd)) (k := 6) (by rw [p.1]; rfl)) (fin w p)).mono
          (fun _ _ => id) (by have := toll_mono g (show (code (.list (.inl (tidy f).L) : Name P.B)).size + 12 ≤ (code f).size + 320 by omega); omega)).after (c' := .fst) (k := 1) rfl).mono
      (fun _ _ u => ⟨u.1, by have := u.2; omega⟩) (by omega)
end Cost.Range.Lists
