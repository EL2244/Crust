import Refine.Nilas.Proof.Leak.Win
import Refine.Nilas.Proof.Game.Rules
import Refine.Nilas.Proof.Game.BoundU
/-! # From single moves to the whole game with leaks, and the counts of the reduction -/
noncomputable section
namespace Refine.Nilas.Leaky
open Aeneas Aeneas.Std Common Rust nilas Classical Function MeasureTheory
open Refine.Nilas.Code hiding Move State host Adversary game chance relay Below ask Moves Attacker relayed few fewQ forger mainTerms Cached
  layer noting carries
variable {Y : Setting} (C : Calls Y) (g : Y.Table) (a : Rho × Mat)

theorem law_leak (κ) {α : Type} (p : Below Y α) (u) : Common.fixed g ((p.serve (Nilas.Leak.host Y.P Y.I a) u).via
    (Nilas.signing Y.P Y.I κ)) = lawWith (hostL g a κ) p u := by
  induction p generalizing u with
  | ret x => rfl
  | draw l k ih => exact congrArg (PMF.bind l) (funext fun b => ih b u)
  | ask x k ih =>
    refine ((congrArg (Common.fixed g) (Code.via_bind ..)).trans (Code.fixed_bind ..)).trans ?_
    exact congrArg _ (funext fun w => ih w.1 w.2)
/-- The model's test of a win. -/
def ending (whole : Bool) (o : Nilas.Output Y.I) (u : Nilas.Leak.Seen Y.P Y.I) : Nilas.Code Bytes Y.P.b Prop :=
  if whole then Nilas.wins Y.P Y.I a o (Nilas.Leak.touched u) else
    Nilas.Leak.tested Y.P Y.I a o u >>= Nilas.wins Y.P Y.I a o
theorem fixed_ending (o u) : Common.fixed g (ending a false o u) =
    Common.fixed g (Nilas.wins Y.P Y.I a o (Nilas.Leak.exposed a u (vouchOf g a o))) := rfl
theorem ending_keys (whole o) {κ κ'} (h : Alike' κ κ') {u v} (s : Swapped κ κ' u v) :
    Common.fixed g (ending a whole o v) = Common.fixed g (ending a whole o u) := by
  obtain ⟨rfl, rfl⟩ := s
  cases whole
  · rw [fixed_ending, fixed_ending]; exact congrArg _ (wins_keys a o (Nilas.Leak.exposed a u _) h)
  · exact congrArg _ (wins_keys a o (Nilas.Leak.touched u) h)
theorem carries (ok : Y.Ok) {ps} (good : Good C g a ps) (hf : ∀ x, Follows C g a ps x) (whole : Bool)
    (p : Prog (Move Y) Reply Output) {κ'} (h : Alike' (keysOf ps) κ') :
    mean (Common.fixed g (p.serve (host C.X (C.O g a)) (⟨ps, [], fun _ => none, 0, [], false, []⟩, [])))
        (fun r => ind (@wins Y (C.X (C.O g a)) r.1 (@tested (C.X (C.O g a)) whole r.1 r.2))) ≤
      mean (Common.fixed g (((p.serve relay (start (ps.map (·.lasting)))).serve (Nilas.Leak.host Y.P Y.I a)
        (⟨κ', [], fun _ => none, 0, []⟩, [])).via (Nilas.signing Y.P Y.I κ')))
        fun v => mean (Common.fixed g (ending a whole (v.1.1.read (C.mat a)) v.2)) ind := by
  have one (o u) : mean (Common.fixed g (ending a whole (Output.read (C.mat a) o) u)) ind ≤ 1 := mean_le_one _ fun _ => ind_le_one _
  rw [fixed_serve', law_leak, lawWith_serve', mean_map]
  refine le_trans ?_ ((coupled_run (J := fun u v : Book × _ => u.1 = v.1 ∧ Swapped (keysOf ps) κ' u.2 v.2) (swap_step g a h) p
    (start (ps.map (·.lasting)), ⟨keysOf ps, [], fun _ => none, 0, []⟩, []) (start (ps.map (·.lasting)), ⟨κ', [], fun _ => none, 0, []⟩, [])
      ⟨rfl, rfl, rfl⟩ _ (fun u => mean (Common.fixed g (ending a whole (Output.read (C.mat a) u.1) u.2.2)) ind) (fun u => one u.1 u.2.2)
      fun u v e => ?_).trans_eq (by rw [one_mul, add_zero]; rfl))
  swap
  · rw [e.1, ending_keys g a whole _ h e.2.2]
  refine le_trans ?_ (defer (lotLaw Y) (earlyL (hostL g a (keysOf ps))) (readL _) (lateL _) Unread (step_idle _)
    (step_once _ ok) (fun o u => mean (Common.fixed g (ending a whole (Output.read (C.mat a) o) u)) ind) one p _ (fun _ => none) _
    fun _ c => absurd rfl c)
  refine (coupled_run (J := fun s (u : Book × Tab × _) => RelL ps (C.O g a) s u.1 u.2.1 u.2.2)
    (fun x s u => follows_leak C g a ps hf x s u.1 u.2.1 u.2.2) p (⟨ps, [], fun _ => none, 0, [], false, []⟩, [])
      (start (ps.map (·.lasting)), fun _ => none, ⟨keysOf ps, [], fun _ => none, 0, []⟩, []) ⟨⟨[], fun _ => none, 0, []⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => trivial, rfl, rfl⟩, rfl, rfl, ⟨fun _ _ => rfl, nofun⟩, nofun, rfl, rfl, nofun, nofun⟩
    _ _ (fun _ => ind_le_one _) fun u v e => ?_).trans_eq (by rw [one_mul, add_zero])
  by_cases w : @wins Y (C.X (C.O g a)) u.1 (@tested (C.X (C.O g a)) whole u.1 u.2)
  swap; · rw [eq_false w, ind_false]; exact zero_le
  rw [← e.1]
  cases whole
  · rw [fixed_ending, win_exposed C g a ps good e.2 w, mean_pure]; exact ind_le_one _ |>.trans_eq ind_true.symm
  · rw [ending, if_pos rfl, win_whole C g a ps good e.2 w, mean_pure]; exact ind_le_one _ |>.trans_eq ind_true.symm

theorem mean_coins (n : ℕ) (F : (Fin n → Coins × Dig) → ENNReal) : mean (each n fun _ => coinLaw) F =
    mean (each n fun _ => unif Coins) fun s => mean (each n fun _ => unif Dig) fun l => F fun i => (s i, l i) := by
  induction n with
  | zero =>
    have z : ∀ {α : Type} (p : Fin 0 → PMF α), each 0 p = PMF.pure Fin.elim0 := fun _ => rfl
    simp only [z, mean_pure]; exact congrArg F (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [each_cons, coinLaw, mean_bind, mean_map]
    refine mean_congr _ fun s _ => ?_
    simp only [← coinLaw.eq_1, ih]
    rw [mean_comm]
    refine mean_congr _ fun ss _ => mean_congr _ fun l _ => mean_congr _ fun ls _ => congrArg F (funext fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
theorem enrol_lasting [nilas.Ext] (set) : ∀ (cs : List (Coins × Dig)) {ps}, cs.mapM (enrol set) = some ps →
    ps.map (·.lasting) = cs.map (·.2)
  | [], _, e => by cases e; rfl
  | c :: cs, _, e => by
    rw [List.mapM_cons] at e
    obtain ⟨x, ex, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨xs, es, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.1 ex
    exact congrArg (c.2 :: ·) (enrol_lasting set cs es)
/-- The model's game, for both tests of a win. -/
def modelGame (whole : Bool) (n : ℕ) (B : Nilas.Leak.Adversary Y.P Y.I) : Nilas.Code Bytes Y.P.b Prop := do
  let a ← sample (unif (Rho × Mat))
  let keys := List.ofFn (← each n fun _ => Nilas.onH Y.P Y.I Y.I.keygen)
  let r ← ((B (a, keys.map (·.1))).serve (Nilas.Leak.host Y.P Y.I a) (⟨keys, [], fun _ => none, 0, []⟩, [])).via
    (Nilas.signing Y.P Y.I keys)
  ending a whole r.1 r.2
theorem game_le (H : Claim) (ok : Y.Ok) (hf : ∀ a ps x, Good C g a ps → Follows C g a ps x) (whole : Bool) (n : ℕ) (A : Adversary Y) :
    Common.fixed g (game whole C.toOutside g n A) True ≤ Common.fixed g (modelGame whole n (toLeak C.mat A)) True + n / 2 ^ 256 := by
  rw [← mean_ind_true, ← mean_ind_true]
  have drawn : Common.fixed g (sample (unif (Rho × Mat)) : Nilas.Code Bytes Y.row.b _) = unif (Rho × Mat) := PMF.bind_pure _
  have coins : Common.fixed g (do let seed ← sample (unif Coins); let lasting ← sample (unif Dig); pure (seed, lasting) :
    Nilas.Code Bytes Y.row.b _) = coinLaw := rfl
  have keys := (fixed_each g fun _ : Fin n => Nilas.onH Y.P Y.I Y.K.enrol).trans
    ((congrArg (each n) (funext fun _ => fixed_enrol C g)).trans (each_map' ..))
  have fb : ∀ {α β : Type} (p : Nilas.Code Bytes Y.row.b α) (f : α → Nilas.Code Bytes Y.row.b β),
    Common.fixed g (p >>= f) = (Common.fixed g p).bind fun x => Common.fixed g (f x) := fun p f => Code.fixed_bind g p f
  rw [game, modelGame, fb, fb (sample _), drawn, mean_bind, mean_bind]
  have bad : mean (unif (Rho × Mat)) (fun a => mean (each n fun _ => unif Coins)
      fun s => ind (∃ i, rhoOf C g (s i) = a.1)) ≤ n / 2 ^ 256 := by
    rw [mean_comm]; exact (mean_mono _ fun cs _ => seed_met _).trans_eq (mean_const _ _)
  refine le_trans ?_ (add_le_add_right bad _)
  rw [← mean_add]
  refine mean_mono _ fun a _ => ?_
  rw [fb, show ∀ f : _ → Nilas.Code Y.I.PK Y.P.b Prop, Common.fixed g ((each n fun _ => Nilas.onH Y.P Y.I Y.I.keygen) >>= f) =
      ((each n fun _ => coinLaw).map fun v i => keyFrom C g (v i)).bind fun x => Common.fixed g (f x) from
      fun f => (Code.fixed_bind ..).trans (congrArg (PMF.bind · _) keys), fixed_each, coins, mean_bind, mean_bind, mean_map,
    mean_coins, mean_coins, ← mean_add]
  refine mean_mono _ fun s _ => ?_
  by_cases hb : ∃ i, rhoOf C g (s i) = a.1
  · rw [eq_true hb, ind_true]
    exact (mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _).trans le_add_self
  refine le_trans ?_ le_self_add
  refine (mean_const (each n fun _ => unif Dig) _).ge.trans (mean_mono _ fun l' _ => ?_)
  have e : ∀ (κ : List (Bytes × Kept)), κ.length = n → mean (Common.fixed g ((((toLeak C.mat A (a, κ.map (·.1))).serve
      (Nilas.Leak.host Y.P Y.I a) (⟨κ, [], fun _ => none, 0, []⟩, [])).via (Nilas.signing Y.P Y.I κ)) >>=
        fun r => ending a whole r.1 r.2)) ind = mean (each n fun _ => unif Dig) fun l =>
      mean (Common.fixed g ((((A (a, κ.map (·.1))).serve relay (start (List.ofFn l))).serve (Nilas.Leak.host Y.P Y.I a)
        (⟨κ, [], fun _ => none, 0, []⟩, [])).via (Nilas.signing Y.P Y.I κ)))
        fun v => mean (Common.fixed g (ending a whole (v.1.1.read (C.mat a)) v.2)) ind := fun κ hκ => by
    rw [fb, mean_bind, law_leak, toLeak, List.length_map, hκ]
    show mean (PMF.bind (secrets n) _) _ = _
    rw [secrets, show ∀ f (q : PMF (Fin n → Dig)), List.ofFn <$> q = q.map List.ofFn from fun _ _ => rfl, mean_bind, mean_map]
    refine mean_congr _ fun l _ => ?_
    rw [law_leak]
    exact (congrArg (mean · _) (lawWith_map' ..)).trans (mean_map ..)
    exact ()
  refine le_trans (mean_mono _ fun l _ => ?_) (e _ List.length_ofFn).ge
  obtain ⟨ps, e1, k, good⟩ := enrol_all C g a H (List.ofFn fun i => (s i, l i)) fun c hc e => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    exact hb ⟨i, e⟩
  have like : Alike' (keysOf ps) (List.ofFn fun i => keyFrom C g (s i, l' i)) := by
    rw [k, Alike', List.map_map, List.map_ofFn, List.map_ofFn]; rfl
  have pk : (List.ofFn fun i => keyFrom C g (s i, l' i)).map (·.1) = ps.map Party.key := like.firsts.symm.trans List.map_map
  have ls : List.ofFn l = ps.map (·.lasting) := by rw [@enrol_lasting (C.X (C.O g a)) _ _ _ e1, List.map_ofFn]; rfl
  rw [e1, pk, ls]
  refine le_trans (le_of_eq ?_) (carries C g a ok good (fun x => hf a ps x good) whole _ like)
  exact (congrArg (mean · _) (fb ..)).trans ((mean_bind ..).trans (mean_congr _ fun _ _ => mean_pure ..))
theorem chance_le {whole n} {A : Adversary Y} {G : Nilas.Code Bytes Y.P.b Prop}
    (h : ∀ g, Common.fixed g (game whole C.toOutside g n A) True ≤ Common.fixed g G True + n / 2 ^ 256) :
    chance whole C.toOutside n A ≤ ENNReal.ofReal (lazy Nilas.Point.law G (fun _ => none) True).toReal + n / 2 ^ 256 := by
  let _ : ∀ z : Nilas.Point Bytes Y.row.b, MeasurableSpace z.Ans := fun _ => ⊤
  have : ∀ z : Nilas.Point Bytes Y.row.b, DiscreteMeasurableSpace z.Ans := fun _ => ⟨fun _ => trivial⟩
  have : ∀ z : Nilas.Point Bytes Y.row.b, Countable z.Ans := fun z => by cases z <;> infer_instance
  have e := Common.drawn _ _ _ Nilas.Point.law G ind
  rw [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← mean_ind_true]
  refine (lintegral_mono h).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  refine add_le_add_left (le_trans (lintegral_mono fun g => (mean_ind_true _).ge) e.ge) _

/-! ## Counts -/
theorem relay_calls (o : Code.Move Y → Bool) (o' : Nilas.Move Y.P Y.I → Bool) (c : Bool)
    (h : ∀ x t, (Code.relay x t).Calls o' (1 * (o x).toNat)) (h9 : ∀ p, o' (.corrupt p) = o (.corrupt p)) (x : Move Y) (b : Book) :
    (relay x b).Calls (Sum.elim o' fun _ => c) (1 * (Sum.elim o (fun _ => c) x).toNat) := by
  rcases x with x | ℓ
  · by_cases hx : ∃ p, x = .corrupt p
    · obtain ⟨p, rfl⟩ := hx
      exact ⟨((congrArg Bool.toNat (h9 p)).trans (one_mul _).symm).le, fun r => by cases r; exacts [trivial, fun _ => trivial]⟩
    · rw [relay_other fun p e => hx ⟨p, e⟩, ← one_mul (1 * _)]
      exact (Prog.Calls.via (fun y => (Prog.Calls.call (R := Nilas.Leak.Reply Y.P Y.I) (o := Sum.elim o' fun _ => c) (.inl y)).mono
        (one_mul _).ge) (h x _)).map
  · refine ⟨(one_mul _).ge, fun r => ?_⟩
    cases r <;> cases b.notes.runs ℓ <;> first | trivial | exact fun _ => trivial
theorem calls_oracle (x : Move Y) (b : Book) : (relay x b).Calls Nilas.Leak.Call.isOracle (1 * (Move.isOracle x).toNat) :=
  relay_calls _ _ false (Code.relay_calls _ _ (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)) (fun _ => rfl) x b
theorem calls_offer (x : Move Y) (b : Book) : (relay x b).Calls Nilas.Leak.Call.isOffer (1 * (Move.isOffer x).toNat) :=
  relay_calls _ _ false (Code.relay_calls _ _ (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)) (fun _ => rfl) x b
theorem calls_other (x : Move Y) (b : Book) :
    (relay x b).Calls (fun y => !Nilas.Leak.Call.isOracle y) (1 * (!Move.isOracle x).toNat) := by
  have := relay_calls (fun x => !x.isOracle) (fun x => !x.isOracle) true (Code.relay_calls _ _ (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl))
    (fun _ => rfl) x b
  convert this using 2
  · next y => cases y <;> rfl
  · cases x <;> rfl
theorem calls_toLeak {o : Move Y → Bool} {o'} (h : ∀ x b, (relay x b).Calls o' (1 * (o x).toNat)) (mat) {A : Adversary Y} {k i}
    (hA : (A i).Calls o k) : (toLeak mat A i).Calls o' k := fun l => by
  simpa using (Prog.Calls.serve h hA (start l)).map
theorem moves_toLeak (mat) {A : Adversary Y} {qS U w} (h : Moves A qS U w) : Nilas.Leak.Moves Y.P Y.I (toLeak mat A) qS U w :=
  fun i => ⟨calls_toLeak calls_other mat (h i).1, calls_toLeak calls_offer mat (h i).2.1,
    fun l => leaves_serve _ _ (fun r k => by simpa [Output.read] using k) _ (h i).2.2 _⟩

/-! ## The rules on oracles, and quantum adversaries -/
def noting (x : Move Y) (s : Book × Input Y) : Below Y (Reply x × Book × Input Y) := (fun v => (v.1, v.2, s.2)) <$> relay x s.1
def layer (mat : Rho × Mat → Rho → Mat) : Layer (Input Y) (Reply (Y := Y)) Output (Input Y) (Nilas.Leak.Reply Y.P Y.I) (Nilas.Output Y.I) :=
  ⟨Book × Input Y, Empty, Nothing, fun _ => .pure (), fun i => (fun l => (i, start l, i)) <$> sample (secrets i.2.length),
    fun x s => up (noting x s), fun o s => pure (o.read (mat s.2.1))⟩
theorem run_layer (mat : Rho × Mat → Rho → Mat) (A : Adversary Y) : (layer mat).run A = toLeak mat A := by
  funext i
  have s (p : Prog (Move Y) Reply Output) (b : Book) : (p.serve (fun x s => up (noting x s)) (b, i)).bind
      (fun r => pure (r.1.read (Y := Y) (mat r.2.2.1))) = up ((fun r => r.1.read (mat i.1)) <$> p.serve relay b) := by
    induction p generalizing b with
    | ret a => rfl
    | draw l k ih => exact congrArg (Prog.draw l) (funext fun c => ih c b)
    | ask x k ih =>
      show Prog.bind (Prog.bind (Prog.via _ (Prog.bind _ _)) _) _ = Prog.via _ (Prog.bind (Prog.bind _ _) _)
      rw [Code.bind_bind, Code.bind_bind, Code.via_bind, Code.via_bind, Code.bind_bind]
      exact congrArg _ (funext fun v => ih v.1 v.2)
  have e : (layer mat).run A i = aside (fun _ => .pure ()) (up (toLeak mat A i)) :=
    congrArg (aside _) (congrArg (Prog.draw _) (funext fun l => s (A i) (start l)))
  rw [e, aside, keeps_up, Functor.map_map]; exact id_map _
theorem bounds_toLeak (mat) (A : Adversary Y) (v : Rules) (h : v.Bounds Move.isOracle A) :
    v.Bounds Nilas.Leak.Call.isOracle (toLeak mat A) := by
  rw [← run_layer]
  refine Hop.rulesPass _ _ _ _ _ _ _ _ (layer mat) Move.isOracle Nilas.Leak.Call.isOracle id (fun x s hx => ?_)
    ⟨(start [], (0, 0), [])⟩ A v 0 (fun i l _ => ?_) h
  · rcases x with x | _ <;> [cases x; skip] <;> cases hx
    next z => exact ⟨.ask (.inl (.inl (.point z))) .ret, rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  · show (layer mat).Mine _ _ (A i) (start l, i) 0
    generalize ((start l, i) : (layer mat).σ) = s
    induction A i generalizing s with
    | ret a => trivial
    | draw l k ih => exact fun b _ => ih b s
    | ask x k ih =>
      show ite _ _ _
      split_ifs with hx
      · exact fun r => ih r s
      · have c := calls_up (p := noting x s) (calls_oracle x s.1).map.law
        rw [Bool.not_eq_true] at hx
        rw [hx] at c
        exact Law.spends_of_calls (k := 0) c le_rfl fun r m _ => Hop.Pass.mine_mono (ih r.1 r.2) (Nat.zero_le m)
theorem carried_of (H : Claim) (hf : ∀ (Y : Setting) (C : Calls Y) g a ps x, Y.Ok → Good C g a ps → Follows C g a ps x) : Carried :=
  fun Y C n A ok => ⟨chance_le C fun g => game_le C g H ok (fun a ps x => hf Y C g a ps x ok) false n A,
    chance_le C fun g => game_le C g H ok (fun a ps x => hf Y C g a ps x ok) true n A,
    fun _ _ _ => moves_toLeak _, fun _ h i => calls_toLeak calls_oracle _ (h i), bounds_toLeak _ A⟩

theorem relay_pointwise : Law.Pointwise Move.isOracle Nilas.Leak.Call.isOracle 1 (relay (Y := Y)) := fun x t hx => by
  rcases x with x | _ <;> [cases x; skip] <;> cases hx
  next z => exact ⟨ask (.inl (.point z)), ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩
theorem caps_relay {S : Quantum.Regs} {α β : Type} (fin : α → β) {t : Quantum.Tree S (Move Y) Reply α} {q d h : ℕ}
    (ht : t.Caps Move.isOracle (Law.Plain Move.isOracle · 1) q d h) (s : Book) :
    (t.serve relay (fun a _ => pure (fin a)) s).Caps Nilas.Leak.Call.isOracle (Law.Plain Nilas.Leak.Call.isOracle · 1) q d h := by
  induction t generalizing s q d h with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (ht b hb) s
  | ask x k ih =>
    exact Quantum.caps_after.2 (Law.spends_of_calls (by simpa using (calls_oracle x s).law) ht.1 fun r m l =>
      (ih r.1 (ht.2 r.1) r.2).mono (fun _ e => e) le_rfl le_rfl l)
  | act m op k ih => exact ⟨ht.1, fun o => ih o (ht.2 o) s⟩
  | layer l f k ih => exact ⟨fun x => Quantum.plain_served relay_pointwise (ht.1 x) s, ht.2.1, ht.2.2.1, ih ht.2.2.2 s⟩
theorem fewQ_eq (A : Attacker Y) : fewQ A = ⟨A.S, A.start, fun i => Nilas.U.Dropped.tmap (Output.drop 1) (A.tree i)⟩ := by
  simp only [fewQ, ending_eq]
theorem fewQ_shadow (A : Attacker Y) : (fewQ A).shadow = few A.shadow := by
  rw [fewQ_eq]; exact funext fun _ => Nilas.U.Dropped.tmap_shadow _ _ _
open Nilas.U.Dropped in
theorem moves_few {A : Adversary Y} {qS U w} (hA : Moves A qS U w) : Moves (few A) qS U w := fun i =>
  ⟨calls_map _ _ _ _ (hA i).1, calls_map _ _ _ _ (hA i).2.1,
    leaves_map' _ _ _ (fun o e => by unfold Output.drop; split_ifs <;> exact e) _ (hA i).2.2⟩
theorem staysQuantum : StaysQuantum := fun Y => ⟨fun X O x s hx => by
    rcases x with x | _ <;> [cases x; skip] <;> cases hx
    next z => exact ⟨call z, ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩,
  fun mat A q d h c => ⟨⟨c.1, fun i l _ => caps_relay _ (c.2 i) _⟩, fun i => Alike.draw _ fun l _ =>
    Quantum.shadow_serve (fun o _ => pure (Output.read (mat i.1) o)) (c.2 i) (fun _ u => Quantum.stays_plain relay_pointwise u) _ _,
    fewQ_shadow A, by rw [fewQ_eq]; exact ⟨c.1, fun i => Nilas.U.Dropped.tmap_caps _ _ _ _ _ _ _ (c.2 i)⟩, fun _ _ _ => moves_few⟩⟩
end Refine.Nilas.Leaky
