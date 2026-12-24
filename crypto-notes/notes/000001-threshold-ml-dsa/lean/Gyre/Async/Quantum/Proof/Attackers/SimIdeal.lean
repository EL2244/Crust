import Gyre.Async.Quantum.Proof.Attackers.Above
import Gyre.Async.Quantum.Proof.Attackers.Dealt
import Gyre.Async.Quantum.Proof.Attackers.SimCount
import Common.OracleGames.Proof.Nest
open Gyre.Async.Game Common Common.Coin Quantum
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Quantum
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Classical
variable {Q α β : Type} {R : Q → Type}
theorem same_unif [Fintype β] [Nonempty β] {f : β → Coin.Prog Q R α} {g : β → Common.Prog Q R α}
    (h : ∀ b, Same (ofCoins (f b)) (g b)) : Same (ofCoins (Coin.unif β >>= f)) (.draw (Common.unif β) g) :=
  (same_of_alike (alike_unif_bind β f)).trans (.draw _ fun b _ => h b)
theorem same_bind {γ : Type} (p : PMF β) (q : β → PMF γ) (k : γ → Common.Prog Q R α) :
    Same (.draw p fun b => .draw (q b) k) (.draw (p.bind q) k) := same_of_alike (Alike.split p q k).symm
theorem same_map {γ : Type} (p : PMF β) (f : β → γ) (k : γ → Common.Prog Q R α) :
    Same (.draw p fun b => k (f b)) (.draw (p.map f) k) := same_of_alike (.map p f fun _ _ => .refl _)
theorem coins_serve_map {Q' σ : Type} {R' : Q' → Type} (h : (x : Q) → σ → Coin.Prog Q' R' (R x × σ)) (g : α → β) (p : Coin.Prog Q R α)
    (s : σ) : (g <$> p).serve h s = (fun r => (g r.1, r.2)) <$> p.serve h s := by
  induction p generalizing s with
  | ret a => rfl
  | coin n k ih => exact congrArg (Prog.coin n) (funext fun i => ih i s)
  | ask x k ih => exact (bind_congr (m := Coin.Prog Q' R') fun r : R x × σ => ih r.1 r.2).trans (_root_.map_bind (m := Coin.Prog Q' R') ..).symm
def askHash : Hash Ask.Reply := fun x => Common.call (Ask.hash x)
theorem plain_entry {G X Y β : Type} {RG : G → Type} [Zero Y] {m : G → Bool} {s : Finset X} {get : s → Common.Prog G RG Y}
    (h : ∀ z, Law.Plain m (get z) 1) (y : X) (f : Y → β) : Law.Plain m (f <$> entry s get y) 1 := by
  refine (plain_map f).2 ?_
  unfold entry; split
  exacts [h _, trivial]
theorem fix_entry {G Z X Y : Type} {RG : G → Type} {W : Z → Type} [Zero Y] (g : (z : Z) → W z) {s : Finset X}
    {get : s → Common.Prog (G ⊕ Z) (Two RG W) Y} {t : s → Y} (h : ∀ z, fixSide g (get z) = .ret (t z)) (y : X) :
    fixSide g (entry s get y) = .ret (table s t y) := by
  unfold entry table; split
  exacts [h _, rfl]
theorem serve_plain {G Z σ : Type} {RG : G → Type} {W : Z → Type} (g : (z : Z) → W z) {m : G → Bool} {k}
    {q : Common.Prog (G ⊕ Z) (Two RG W) α} (hq : Law.Plain (Sum.elim m fun _ => true) q k)
    {h : (x : G) → σ → Common.Prog G RG (RG x × σ)} {s} (hh : ∀ x, m x → h x s = (·, s) <$> Common.call x) :
    (fixSide g q).serve h s = (·, s) <$> fixSide g q := by
  induction q generalizing k with
  | ret a => rfl
  | draw => exact hq.elim
  | ask c f ih =>
    rcases c with x | z
    · refine (congrArg (Common.Prog.bind · _) (hh x hq.1)).trans (congrArg (Common.Prog.ask x) (funext fun r => ih r (hq.2.2 r)))
    · exact ih _ (hq.2.2 _)
theorem cost_noted {q : Game.Sim α} {n} {P : α → Prop} (h : Cost q n P) (l) : Cost (q.serve Strong.noted l) n fun r => P r.1 := by
  induction q generalizing n l with
  | ret a => exact h
  | coin c k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih => cases x <;> exact ⟨h.1, fun r => ih r (h.2 r) _⟩
namespace Ideal
open Gyre.Async.Digests Gyre.Async.Rule
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] (p : Game.Setup L) (H : Bytes → Common.Out) (S : Game.Inputs L)
  (u : Public)
def kept (a : ℕ) : Keeps (Call₂.Reply (L := L)) Ask.Reply :=
  let K := keeps p S a askHash
  ⟨K.Z, K.V, K.ν, List (Dealing L), fun ds => K.fits (ds, false), fun ds => K.ans (ds, false)⟩
def answerOn (g : (z : Cell S) → z.Value) := p.answer u H (inField sidOf (table S.1.1 fun z => g (.inl z)))
  (inField sidOf (table S.1.1 fun z => g (.inr (.inl z)))) (inField (·.s) (table S.1.2.1 fun z => g (.inr (.inr (.inl z)))))
  (bytes S.1.2.2 fun z => g (.inr (.inr (.inr (.inl z))))) (table S.2 fun z => g (.inr (.inr (.inr (.inr z)))))
def start : Rec L := ⟨.init, fun _ => [], fun _ => [], fun _ _ => none, 0, 0, 0, 0, []⟩
def draws : PMF ((z : Cell S) → z.Value) :=
  (Common.unif (S.1.1 → V L)).bind fun a => ((Common.unif (S.1.1 → V L)).bind fun b => ((Common.unif (S.1.2.1 → V L)).bind
    fun c => ((Common.unif (S.1.2.2 → Fin (2 ^ 256))).bind fun d => (Common.unif (S.2 → V L)).map (pair d)).map
      (pair c)).map (pair b)).map (pair a)
theorem whole (a : ℕ) : Whole (kept p S a).ν (draws S) := by
  have e : (kept p S a).ν = both (fun _ => Common.unif (V L)) (both (fun _ => Common.unif (V L)) (both (fun _ => Common.unif (V L))
      (both (fun _ => Common.unif (Fin (2 ^ 256))) fun _ => Common.unif (V L)))) := by
    funext z; rcases z with _ | _ | _ | _ | _ <;> rfl
  rw [e]
  exact (whole_unif _ _).pair ((whole_unif _ _).pair ((whole_unif _ _).pair ((whole_unif _ _).pair (whole_unif _ _))))
theorem same_draws (F : ((z : Cell S) → z.Value) → Coin.Prog Q R α) :
    Same (ofCoins (do
      let a ← Coin.unif (S.1.1 → V L); let b ← Coin.unif (S.1.1 → V L); let c ← Coin.unif (S.1.2.1 → V L)
      let d ← Coin.unif (S.1.2.2 → Fin (2 ^ 256)); let e ← Coin.unif (S.2 → V L)
      F (pair a (pair b (pair c (pair d e)))))) (.draw (draws S) fun g => ofCoins (F g)) := by
  refine .trans (same_unif fun a => ?_) (same_bind _ _ _)
  refine .trans (.trans (same_unif fun b => ?_) (same_bind _ _ _)) (same_map _ _ _)
  refine .trans (.trans (same_unif fun c => ?_) (same_bind _ _ _)) (same_map _ _ _)
  refine .trans (.trans (same_unif fun d => ?_) (same_bind _ _ _)) (same_map _ _ _)
  exact .trans (same_unif fun e => .refl _) (same_map _ (pair d) fun g => ofCoins (F (pair a (pair b (pair c g)))))
def host (g : (z : Cell S) → z.Value) := nest (relay p) (answerOn p H S u g)
theorem host_call (a g x s) (hx : oracle x) : ofCoins (host p H S u g x s) =
    (·, s) <$> fixSide g ((kept p S a).ans (dealings s.1) x) := by
  obtain ⟨xs, m⟩ := s
  rcases x with (x | ⟨s, b, i, l, h, x⟩ | x | x) | x | ⟨x, v⟩
  · simp only [kept, keeps, behindIn_dealings]
    generalize e : onPlace (behind p xs) x = y
    have : ofCoins (host p H S u g (.old (.hash x)) (xs, m)) =
        .ret ((p.reply H (inField sidOf (table S.1.1 fun z => g (.inl z)))
          (inField (·.s) (table S.1.2.1 fun z => g (.inr (.inr (.inl z))))) 0 (fun _ _ => none) (.old (.hash y)) m.σ).1, xs, m) := by
      subst e; rfl
    rw [this]
    cases y <;> first | rfl | (rw [fixSide_map, fix_entry g fun _ => rfl]; rfl)
  · show ofCoins (_ <$> Coin.Prog.serve _ (if _ then _ else _) _) = _
    split <;> rfl
  · rfl
  · cases hx
  · simp only [kept, keeps, behindIn_dealings]
    rw [fixSide_map, fix_entry g fun _ => rfl]; rfl
  · rfl
theorem plain_ans (a ds x) (hx : oracle x) :
    Law.Plain (Sum.elim (· matches .hash _) fun _ => true) ((kept p S a).ans ds x) 1 := by
  rcases x with (x | _ | x | x) | x | _
  · simp only [kept, keeps]
    split <;> first | trivial | exact plain_entry (fun _ => by exact ⟨rfl, one_pos, fun _ => trivial⟩) _ _
  · trivial
  · exact ⟨rfl, one_pos, fun _ => trivial⟩
  · cases hx
  · exact plain_entry (fun _ => by exact ⟨rfl, one_pos, fun _ => trivial⟩) _ _
  · trivial
def Inv (s : List (Proc ℕ (V L)) × Rec L) (j : ℕ) : Prop :=
  (count s.1 ≤ j ∧ count s.2.σ.procs ≤ j) ∧ AllSmall s.1 ∧ AllSmall s.2.σ.procs
theorem inv_start : Inv (L := L) ([], start) 0 := ⟨⟨le_rfl, le_rfl⟩, nofun, nofun⟩
theorem host_act (g x s j) (hx : ¬ oracle x) (hs : Inv s j) :
    Cost (host p H S u g x s) (1792 + p.NC) fun r => Inv r.2 (j + 1) := by
  obtain ⟨xs, m⟩ := s
  obtain ⟨a, rfl⟩ : ∃ a, x = .old (.act a) := by
    rcases x with (x | _ | x | x) | x | _ <;> first | exact ⟨_, rfl⟩ | exact absurd rfl hx
  refine Cost.map ?_
  show Cost (Coin.Prog.serve _ ((named p xs a).elim _ _) _) _ _
  cases named p xs a with
  | none => exact ⟨⟨hs.1.1.trans (by omega), hs.1.2.trans (by omega)⟩, hs.2⟩
  | some b =>
    refine Cost.bind (m := 0) (P := fun r => Inv (r.1.elim xs (·.1.procs), r.2) (j + 1)) ?_ fun _ h => Cost.pure h
    refine (cost_ahead p u H _ _ _ _ _ m b).bind (m := 0) fun m' e => Cost.pure ?_
    have key (o : Option (State ℕ (V L))) (h : ∀ σ', o = some σ' → count σ'.procs ≤ count m'.σ.procs + 1 ∧ AllSmall σ'.procs) :
        Inv ((o.map fun σ' => (p.hide σ', ([] : List (V L)))).elim xs (·.1.procs), { m' with σ := o.getD m'.σ }) (j + 1) := by
      cases o with
      | none => exact ⟨⟨hs.1.1.trans (by omega), e ▸ hs.1.2.trans (by omega)⟩, hs.2.1, e ▸ hs.2.2⟩
      | some σ' =>
        have k : count σ'.procs ≤ j + 1 := (h σ' rfl).1.trans (by rw [e]; exact Nat.succ_le_succ hs.1.2)
        exact ⟨⟨(count_hide p σ').trans_le k, k⟩, small_hide p (h σ' rfl).2, (h σ' rfl).2⟩
    exact key _ fun _ h => ⟨move_count p h, move_small p h (e ▸ hs.2.2)⟩
theorem above_of (a : ℕ) {σ : Type} {s₀ : σ} {h : ((z : Cell S) → z.Value) → (x : Call₂ (V L)) → σ → Game.Sim (x.Reply × σ)}
    {fin : Forgery → σ → Forgery} {view : σ → List (Proc ℕ (V L)) × Rec L} {F : Adv L → Game.Sim Forgery}
    (h1 : ∀ g x s, oracle x → ofCoins (h g x s) = (·, s) <$> fixSide g ((kept p S a).ans (dealings (view s).1) x))
    (h2 : ∀ g x s j, ¬ oracle x → Inv (view s) j → Cost (h g x s) (1792 + p.NC) fun r => Inv (view r.2) (j + 1))
    (h3 : Inv (view s₀) 0)
    (h4 : ∀ c, Same (ofCoins (F c)) (.draw (draws S) fun g => ofCoins ((fun r => fin r.1 r.2) <$> (c u).serve (h g) s₀))) :
    Above (kept p S a) oracle (· matches .hash _) 1 ((1792 + p.NC) * a) (Nat.card (Cell S))
      (fun 𝒜 : Adv L => ∀ u, (𝒜 u).Calls (!oracle ·) a) (fun 𝒜 u => ofCoins (𝒜 u)) fun 𝒜 => ofCoins (F 𝒜) := by
  have : Fintype (kept p S a).Z := inferInstanceAs (Fintype (Cell S))
  refine above_whole (K := kept p S a) (i := u) (s₀ := s₀) (H := fun g x s => ofCoins (h g x s)) (fin := fin)
    (data := fun s => dealings (view s).1) (Inv := fun s => Inv (view s)) (whole p S a) (fun g x s => h1 g x s)
    (plain_ans p S a) (fun g x s => h2 g x s) h3 (fun s j h k => ⟨(length_dealings _).trans_le (h.1.1.trans k), small_dealings h.2.1⟩)
    (fun c h => calls_ofCoins (h u)) fun c => (h4 c).trans (.of_eq ?_)
  simp only [ofCoins_serve, ofCoins_map]
  rfl
theorem above_sim (a : ℕ) : Above (kept p S a) oracle (· matches .hash _) 1 ((1792 + p.NC) * a) (Nat.card (Cell S))
    (fun 𝒜 : Adv L => ∀ u, (𝒜 u).Calls (!oracle ·) a) (fun 𝒜 u => ofCoins (𝒜 u))
    fun 𝒜 => ofCoins (p.sim H S (wrap p 𝒜) u) := by
  refine above_of p S u a (s₀ := ([], start)) (h := host p H S u) (fin := fun f _ => f) (view := id) (host_call p H S u a)
    (host_act p H S u) inv_start fun c => ?_
  refine (same_draws S fun g => Prod.fst <$> (wrap p c u).serve (answerOn p H S u g) start).trans (.of_eq ?_)
  simp only [host, serve_serve, wrap, Functor.map_map, coins_serve_map]
theorem noted_call (a g x) (s : (_ × Rec L) × Strong.Log) (hx : oracle x) :
    ofCoins (nest (host p H S u g) Strong.noted x s) = (·, s) <$> fixSide g ((kept p S a).ans (dealings s.1.1) x) := by
  have e := serve_plain g (plain_ans p S a (dealings s.1.1) x hx) (h := fun x s => ofCoins (Strong.noted x s))
    (s := s.2) fun | .hash _, _ => rfl
  rw [nest, ofCoins_map, ofCoins_serve, host_call p H S u a g x s.1 hx, serve_map, e]
  simp only [Functor.map_map]
theorem noted_act (g x) (s : (_ × Rec L) × Strong.Log) (j) (hx : ¬ oracle x) (hs : Inv s.1 j) :
    Cost (nest (host p H S u g) Strong.noted x s) (1792 + p.NC) fun r => Inv r.2.1 (j + 1) :=
  Cost.map (cost_noted (host_act p H S u g x s.1 j hx hs) s.2)
theorem marker_draws (𝒜 : Adv L) : Same (ofCoins (Strong.marker p H S 𝒜 u)) (.draw (draws S) fun g => ofCoins
    ((fun r => Strong.mark p u H r.1.2 r.2 r.1.1) <$> ((𝒜 u).serve (answerOn p H S u g) start).serve Strong.noted [])) := by
  refine .trans (.of_eq ?_) (same_draws S _)
  unfold Strong.marker
  congr!
theorem above_marker (a : ℕ) : Above (kept p S a) oracle (· matches .hash _) 1 ((1792 + p.NC) * a) (Nat.card (Cell S))
    (fun 𝒜 : Adv L => ∀ u, (𝒜 u).Calls (!oracle ·) a) (fun 𝒜 u => ofCoins (𝒜 u))
    fun 𝒜 => ofCoins (Strong.marker p H S (wrap p 𝒜) u) := by
  refine above_of p S u a (s₀ := (([], start), [])) (h := fun g => nest (host p H S u g) Strong.noted)
    (fin := fun f s => Strong.mark p u H s.1.2 s.2 f) (view := Prod.fst) (noted_call p H S u a)
    (noted_act p H S u) inv_start fun c => (marker_draws p H S u _).trans (.of_eq ?_)
  simp only [host, serve_serve, wrap, Functor.map_map, coins_serve_map]
end Ideal
end Gyre.Async.Quantum
