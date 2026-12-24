import MoulinMajority.Sealed.Adaptive.Moves.Same.Proof.Points
import MoulinMajority.Sealed.Adaptive.OnBytes.Same.Proof.Desk
/-! # Further points and answers to wishes, at a table -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same
open Classical Function Common Common.Threshold Common.Hop Moulin.Proof
open MoulinMajority.Adaptive.Sessions
open Moulin.Engine (nth)
variable {G : Setup} {C : Finset (Party G)} {ν : MoulinMajority.Sealed.OnBytes.Moves.Made → Dig} {o : (z : Making.Octet G) → Making.Octet.Ans G z} {pk : Party G → Bytes} {cx : ℕ → Bytes}
variable {α β : Type}

theorem nth_self {n : ℕ} (y : Fin n → Fin 256) : (fun k : Fin n => nth y k) = y := funext fun k => by simp [nth]
theorem cut_two (y : Dig) : List.ofFn (fun k : Fin 62 => nth y (k + 2)) = (List.ofFn y).drop 2 := by
  refine List.ext_getElem (by rw [List.length_drop, List.length_ofFn, List.length_ofFn]) fun k a b => ?_
  rw [List.length_ofFn] at a
  rw [List.getElem_ofFn, List.getElem_drop, List.getElem_ofFn, nth, dif_pos (by omega)]
  exact congrArg y (Fin.ext (Nat.add_comm ..))
theorem lookup_mem {A B : Type} [BEq A] [LawfulBEq A] {l : List (A × B)} {a b} (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 h
  simp
/-- A half of a pair key on the static side is read at the input that the whole name gives. -/
theorem half_same {l : MoulinMajority.Sealed.OnBytes.Moves.Making.Tops} (h : Fills ν G cx l) (k a b) (y : MoulinMajority.Sealed.OnBytes.Moves.Handle (G.static C)) :
    Hop.eval (downTable ν o) (MoulinMajority.Sealed.OnBytes.Moves.Making.valueMore pk cx (fun m => (l.lookup m).getD []) (.half k a b y)) =
      fun n : Fin 64 => nth (o (.inr (.inl (.prf (List.ofFn k) (label "pair") ((upHandle ν y).input a b))))) n := by
  obtain ⟨⟨mc, ρ, ρ'⟩, c, c'⟩ := y
  have key : ∀ f ∈ MoulinMajority.Sealed.OnBytes.Moves.Making.further (G := G.static C) pk cx (fun m => (l.lookup m).getD []) (.half k a b (⟨mc, ρ, ρ'⟩, c, c')),
      f = .prf (List.ofFn k) (label "pair") ((upHandle (C := C) ν (⟨mc, ρ, ρ'⟩, c, c')).input a b) := by
    intro f hf
    simp only [MoulinMajority.Sealed.OnBytes.Moves.Making.further, Option.mem_def] at hf
    by_cases e : ρ = ρ'
    · rw [if_pos e] at hf
      refine Eq.trans ?_ (congrArg (Fun.prf _ _) (if_pos e : (upHandle (C := C) ν (⟨mc, ρ, ρ'⟩, c, c')).input a b = _).symm)
      dsimp only [upHandle]
      split_ifs at hf with u
      obtain ⟨rfl, ha, -⟩ := u
      subst e
      rw [h.1 ρ ⟨a, ha⟩]; exact (Option.some.inj hf).symm
    · rw [if_neg e] at hf
      refine Eq.trans ?_ (congrArg (Fun.prf _ _) (if_neg e : (upHandle (C := C) ν (⟨mc, ρ, ρ'⟩, c, c')).input a b = _).symm)
      dsimp only [upHandle]
      obtain ⟨u, hf⟩ := Option.ite_none_right_eq_some.1 hf
      rcases q : l.lookup ⟨mc, ρ, ρ'⟩ with _ | t <;> rw [q] at u hf
      · cases u.2.2.2.2.2
      rw [h.2 _ (lookup_mem q)]; exact (Option.some.inj hf).symm
  rw [MoulinMajority.Sealed.OnBytes.Moves.Making.valueMore]
  swap; · nofun
  swap; · nofun
  rcases q : MoulinMajority.Sealed.OnBytes.Moves.Making.further (G := G.static C) pk cx (fun m => (l.lookup m).getD []) (.half k a b (⟨mc, ρ, ρ'⟩, c, c')) with _ | f
  · rfl
  · rw [key f q]; rfl
theorem up_bareNames (t : MoulinMajority.Task (G.static C)) (parts) : Making.Names cx t.up parts ↔ MoulinMajority.Sealed.OnBytes.Moves.Making.Names cx t parts := by
  have e : (Making.shape (G := G) parts t.committee (MoulinMajority.Sealed.OnBytes.Moves.target t)).map (·.1) = some t.up ↔ (MoulinMajority.Sealed.OnBytes.Moves.Making.shape (G := G.static C) parts t.committee (MoulinMajority.Sealed.OnBytes.Moves.target t)).map (·.1) = some t := by
    rw [up_shape (C := C)]
    cases MoulinMajority.Sealed.OnBytes.Moves.Making.shape (G := G.static C) parts t.committee (MoulinMajority.Sealed.OnBytes.Moves.target t)
    · simp
    · exact ⟨fun u => congrArg some ((task_down_up _).symm.trans ((congrArg (Task.down C) (Option.some.inj u)).trans (task_down_up _))), fun u => congrArg (Option.map MoulinMajority.Task.up) u⟩
  cases t <;> exact and_congr .rfl (and_congr .rfl (and_congr e .rfl))
theorem up_coins (top sv) (d : MoulinMajority.Sealed.OnBytes.Moves.Deal (G.static C)) (i j) : Making.further pk cx (.coins sv d.up i j) = MoulinMajority.Sealed.OnBytes.Moves.Making.further pk cx top (.coins sv d i j) := by
  obtain ⟨t, parts⟩ := d
  refine ite_congr (propext (and_congr (up_bareNames t parts) ?_)) (fun _ => ?_) fun _ => rfl <;> cases t <;> rfl
theorem up_context (top parts ρ ρ') : Making.further (G := G) pk cx (.context parts ρ ρ') = MoulinMajority.Sealed.OnBytes.Moves.Making.further (G := G.static C) pk cx top (.context parts ρ ρ') :=
  ite_congr (propext ⟨fun ⟨S, key, e, n⟩ => ⟨S, key.down, e, (up_bareNames (.reshare S key.down ρ') parts).1 n⟩,
    fun ⟨S, key, e, n⟩ => ⟨S, key.up, e, (up_bareNames (.reshare S key ρ') parts).2 n⟩⟩) (fun _ => rfl) fun _ => rfl
theorem coins_same (top sv) (d : MoulinMajority.Sealed.OnBytes.Moves.Deal (G.static C)) (i j) :
    Hop.eval (downTable ν o) (MoulinMajority.Sealed.OnBytes.Moves.Making.valueMore pk cx top (.coins sv d i j)) = Hop.eval o (Making.valueMore pk cx (.coins sv d.up i j)) := by
  show Hop.eval _ (Option.elim (MoulinMajority.Sealed.OnBytes.Moves.Making.further pk cx top (.coins sv d i j)) _ _) = Hop.eval _ (Option.elim (Making.further pk cx (.coins sv d.up i j)) _ _)
  rw [up_coins top]
  cases MoulinMajority.Sealed.OnBytes.Moves.Making.further pk cx top (.coins sv d i j) <;> rfl
theorem wide_same (top y) : Hop.eval (downTable ν o) (MoulinMajority.Sealed.OnBytes.Moves.Making.valueMore (G := G.static C) pk cx top (.wide y)) = Hop.eval o (Making.valueMore pk cx (.wide y)) :=
  (eval_each (α := Stream) ..).trans (eval_each (α := Stream) o fun j => Making.fn (Making.wideIn _ j)).symm
theorem pad_same (top k rid n) : Hop.eval (downTable ν o) (MoulinMajority.Sealed.OnBytes.Moves.Making.valueMore (G := G.static C) pk cx top (.pad k rid n)) = Hop.eval o (Making.valueMore pk cx (.pad k rid n)) := by
  have e (h) : Making.padIn (G := G) k rid n h = MoulinMajority.Sealed.OnBytes.Moves.Making.padIn (G := G.static C) k rid n h := by rw [Making.padIn, up_inParts (C := C)]; rfl
  simp only [MoulinMajority.Sealed.OnBytes.Moves.Making.valueMore, Making.valueMore, eval_ask, eval_bind, eval_pure, drawn_same, e]
  rfl

variable (ν o pk cx) (T : Making.Site) (index : ℕ → Fin 256) (K : MoulinMajority.Kem) (i : Party G)
/-- The answers to calls of the oracles and of the KEM at the table o. -/
def low (C : Finset (Party G)) : Sides (Two (MoulinMajority.Sealed.OnBytes.Moves.Oracle.Ans (G.static C)) (MoulinMajority.Sealed.OnBytes.Moves.Kem.Ans (G := G.static C))) (Two (Oracle.Ans G) (Kem.Ans (G := G))) where
  σ := MoulinMajority.Sealed.OnBytes.Moves.RealKem.Purse (G.static C) × MoulinMajority.Sealed.OnBytes.Moves.Making.Tops
  σ' := Purse G
  h z s := let r := Hop.eval (downTable ν o) ((MoulinMajority.Sealed.OnBytes.Moves.RealKem.Purse.use K i z s.1).serve ((T.static index).serve pk cx) s.2); (r.1.1, r.1.2, r.2)
  h' z b := Hop.eval o ((Purse.use (Making.gear K G) i z b).via (T.oracle pk cx))
  I s b := b = upPurse s.1 ∧ s.1.pk = pk ∧ Fills ν G cx s.2
theorem ev_low (p : MoulinMajority.Sealed.OnBytes.Moves.Real (G.static C) α) (s) : ev (low ν o pk cx T index K i C).h p s =
    (let r := Hop.eval (downTable ν o) ((p.serve (MoulinMajority.Sealed.OnBytes.Moves.RealKem.Purse.use K i) s.1).serve ((T.static index).serve pk cx) s.2); (r.1.1, r.1.2, r.2)) := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact ih _ s
  | ask z k ih =>
    refine (ih _ _).trans (Eq.symm ?_)
    exact congrArg (fun r : (α × _) × _ => (r.1.1, r.1.2, r.2)) ((congrArg (Hop.eval _) (Law.serve_bind ..)).trans (eval_bind ..))
theorem ev_low' (p : Real G α) (b) : ev (low ν o pk cx T index K i C).h' p b = Hop.eval o ((p.serve (Purse.use (Making.gear K G) i) b).via (T.oracle pk cx)) := by
  induction p generalizing b with
  | ret a => rfl
  | draw q k ih => exact ih _ b
  | ask z k ih =>
    show _ = Hop.eval o (Prog.via _ (Purse.use (Making.gear K G) i z b >>= fun r => (k r.1).serve (Purse.use (Making.gear K G) i) r.2))
    rw [Hop.via_bind, eval_bind]; exact ih _ _
theorem low_oracle (z s) : (low ν o pk cx T index K i C).h (.inl z) s = (let r := Hop.eval (downTable ν o) ((T.static index).serve pk cx z s.2); (r.1, s.1, r.2)) := by
  show (fun r : (_ × MoulinMajority.Sealed.OnBytes.Moves.RealKem.Purse (G.static C)) × MoulinMajority.Sealed.OnBytes.Moves.Making.Tops => (r.1.1, r.1.2, r.2))
    (Hop.eval (downTable ν o) ((T.static index).serve pk cx z s.2 >>= fun r => .ret ((r.1, s.1), r.2))) = _
  rw [eval_bind]; rfl
theorem low_oracle' (z b) : (low ν o pk cx T index K i C).h' (.inl z) b = (Hop.eval o (T.oracle pk cx z), b) := eval_bind _ (T.oracle pk cx z) fun r => .ret (r, b)
variable {ν o pk cx T index K i}
/-- One call on each side, which leaves the states. -/
theorem call_follows (z : MoulinMajority.Sealed.OnBytes.Moves.Oracle (G.static C)) (z' : Oracle G) (u : Oracle.Ans G z' → MoulinMajority.Sealed.OnBytes.Moves.Oracle.Ans _ z) (n : ∀ parts ρ ρ', z ≠ .inr (.context parts ρ ρ'))
    (h : ∀ l, Fills ν G cx l → Hop.eval (downTable ν o) ((T.static index).oracle pk cx (fun m => (l.lookup m).getD []) z) = u (Hop.eval o (T.oracle pk cx z'))) :
    Follows (low ν o pk cx T index K i C) id (.ask (.inl z) .ret) (.ask (.inl z') fun y => .ret (u y)) := ⟨fun s b I => by
  have e : (T.static index).serve pk cx z s.2 = (·, s.2) <$> (T.static index).oracle pk cx (fun m => (s.2.lookup m).getD []) z := by
    rcases z with _ | _ | _ | _ | _ | _ | _ <;> first | rfl | exact (n _ _ _ rfl).elim
  simp only [ev, low_oracle, low_oracle', e, eval_map]
  exact ⟨(h _ I.2.2).symm, I⟩⟩
theorem point_follows (x : MoulinMajority.Sealed.OnBytes.Moves.Spot (G.static C)) : Follows (low ν o pk cx T index K i C) id (MoulinMajority.Sealed.OnBytes.Moves.point x) (.ask (.inl (.inl (.inr x.up))) fun y => .ret (downSpot x y)) :=
  call_follows (.inl (.inr x)) (.inl (.inr x.up)) _ nofun fun _ _ => value_same ..
theorem secret_follows (j c) : Follows (low ν o pk cx T index K i C) id (MoulinMajority.Sealed.OnBytes.Moves.kem (.secret j c)) (kem (.secret j c)) := ⟨fun s b I => by
  obtain ⟨rfl, I⟩ := I; exact ⟨rfl, rfl, I⟩⟩
theorem encaps_follows (j m) : Follows (low ν o pk cx T index K i C) id (MoulinMajority.Sealed.OnBytes.Moves.kem (.encaps j m)) (kem (.encaps j m)) := ⟨fun s b I => by
  obtain ⟨rfl, I⟩ := I; exact ⟨rfl, rfl, I⟩⟩
theorem half_follows (k a b) (h : MoulinMajority.Sealed.OnBytes.Moves.Handle (G.static C)) : Follows (low ν o pk cx T index K i C) id (MoulinMajority.Sealed.OnBytes.Moves.more (.half k a b h))
    ((fun (u : Stream) (n : Fin 64) => nth u n) <$> more (.half (List.ofFn k) ((upHandle ν h).input a b))) :=
  call_follows (.inr (.half k a b h)) (.inr (.half ..)) _ nofun fun _ f => (half_same f ..).trans (congrArg (fun (u : Stream) (n : Fin 64) => nth u n) (nth_self _).symm)
theorem ora_follows (z) : Follows (low ν o pk cx T index K i C) id (.ask (.inl (.inl (.inl z))) .ret) (.ask (.inl (.inl (.inl z))) .ret) :=
  call_follows (.inl (.inl z)) (.inl (.inl z)) id nofun fun _ _ => rfl
theorem coins_follows (y) (t : MoulinMajority.Sealed.OnBytes.Moves.Deal (G.static C)) (a b) : Follows (low ν o pk cx T index K i C) id (MoulinMajority.Sealed.OnBytes.Moves.more (.coins y t a b)) (more (.coins y t.up a b)) :=
  call_follows (.inr (.coins y t a b)) (.inr (.coins y t.up a b)) id nofun fun _ _ => coins_same ..
theorem source_follows (y) : Follows (low ν o pk cx T index K i C) id (MoulinMajority.Sealed.OnBytes.Moves.more (.source y)) (more (.source y)) :=
  call_follows (.inr (.source y)) (.inr (.source y)) id nofun fun _ _ => rfl
theorem wide_follows (y) : Follows (low ν o pk cx T index K i C) id (MoulinMajority.Sealed.OnBytes.Moves.more (.wide y)) (more (.wide y)) :=
  call_follows (.inr (.wide y)) (.inr (.wide y)) id nofun fun _ _ => wide_same (pk := pk) (cx := cx) (fun _ => []) y
theorem pad_follows (k rid) {n n'} (e : n' = n) : Follows (low ν o pk cx T index K i C) id (MoulinMajority.Sealed.OnBytes.Moves.more (.pad k rid n)) (more (.pad k rid n')) :=
  e ▸ call_follows (.inr (.pad k rid n')) (.inr (.pad k rid n')) id nofun fun _ _ => pad_same (pk := pk) (cx := cx) (fun _ => []) k rid n'
theorem key_follows (spare j) (h : Option (MoulinMajority.Sealed.OnBytes.Moves.Handle (G.static C))) : Follows (low ν o pk cx T index K i C) id (MoulinMajority.Sealed.OnBytes.Moves.keyOf i spare j h) (keyOf i spare j (h.map (upHandle ν))) := by
  rcases h with _ | h
  · exact .pure rfl
  refine (secret_follows _ _).next fun k => ?_
  have two (k k' : MoulinMajority.Sealed.OnBytes.Moves.Short) := ((half_follows (o := o) (pk := pk) (cx := cx) (T := T) (index := index) (K := K) (i := i) (ν := ν) k i j h).next fun a => (secret_follows i (h.from j i)).next fun k' =>
    (half_follows k' j i h).next fun b => Follows.pure (f := id) (a := fun n => a n ^^^ b n) rfl)
  exact two k k
theorem secretOf_follows (hedge s) : Follows (low ν o pk cx T index K i C) id (MoulinMajority.Sealed.OnBytes.Moves.secretOf i hedge s) (secretOf i hedge s) :=
  (point_follows (.draw ..)).next fun _ => point_follows (.secret ..)
theorem spot_follows (κ : MoulinMajority.Sealed.OnBytes.Moves.Ring (G.static C)) (y : MoulinMajority.Sealed.OnBytes.Point (G.static C)) : Follows (low ν o pk cx T index K i C) id (MoulinMajority.Sealed.OnBytes.Moves.unspot i κ y <$> MoulinMajority.Sealed.OnBytes.Moves.point (MoulinMajority.Sealed.OnBytes.Moves.spot i κ y))
    (downPoint y <$> unspot i (upRing ν κ) y.up <$> point (spot i (upRing ν κ) y.up)) := by
  have run (k rid) {n n'} (e : n' = n) : Follows (low ν o pk cx T index K i C) id (MoulinMajority.Sealed.OnBytes.Moves.point (.keyed k (.run rid n))) (point (.keyed k (.run rid n'))) := e ▸ point_follows _
  have echo (k th x) {n n'} (e : n' = n) : Follows (low ν o pk cx T index K i C) id (MoulinMajority.Sealed.OnBytes.Moves.point (.keyed k (.echo n th x))) (point (.keyed k (.echo n' th x))) := e ▸ point_follows _
  have mark (k l v) {n n'} (e : n' = n) : Follows (low ν o pk cx T index K i C) id (MoulinMajority.Sealed.OnBytes.Moves.point (.keyed k (.mark l n v))) (point (.keyed k (.mark l.up n' v))) := e ▸ point_follows _
  have streams (k) {n n'} (e : n' = n) : Follows (low ν o pk cx T index K i C) id (MoulinMajority.Sealed.OnBytes.Moves.point (.streams k n)) ((fun (y : PairStreams) u => y (MoulinMajority.Use.up u)) <$> point (.streams k n')) := e ▸ point_follows _
  have bind (k rid) {n n'} (e : n' = n) : Follows (low ν o pk cx T index K i C) id (MoulinMajority.Sealed.OnBytes.Moves.point (.bindKey k rid n)) (point (.bindKey k rid n')) := e ▸ point_follows _
  have plain := point_follows (ν := ν) (o := o) (pk := pk) (cx := cx) (T := T) (index := index) (K := K) (i := i) (MoulinMajority.Sealed.OnBytes.Moves.spot i κ y)
  rcases y with _ | ⟨_, ⟨_, _, _⟩ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  case run => exact run _ _ (up_rising ..)
  case echo => exact echo _ _ _ (up_marks ..)
  case mark => exact mark _ _ _ (up_nums ..)
  case streams => exact streams _ (up_nums (ν := ν) none ..)
  case bindKey => exact bind _ _ (up_nums (ν := ν) none ..)
  all_goals exact plain
theorem Follows.mapped {Q Q' α' β' : Type} {R : Q → Type} {R' : Q' → Type} {E : Sides R R'} {g : α → α'} {p p'} {k : α → Prog Q R β} {k' : α' → Prog Q' R' β'} {u : β' → β}
    (hp : Follows E g p p') (hk : ∀ a, Follows E id (k a) (u <$> k' (g a))) : Follows E id (p >>= k) (u <$> (p' >>= k')) := by
  rw [_root_.map_bind]; exact hp.bind hk
theorem real_follows (spare hedge) (x : MoulinMajority.Sealed.OnBytes.Moves.Wish (G.static C)) (n : ∀ parts ρ ρ', x ≠ .context parts ρ ρ') :
    Follows (low ν o pk cx T index K i C) id (x.real i spare hedge) (downWish ν x <$> (x.up ν).real i spare hedge) := by
  cases x with
  | old κ x =>
    have e : peers i x.up = MoulinMajority.Sealed.OnBytes.Moves.peers i x := by cases x <;> rfl
    have m {l l' : List (Party G)} (e : l' = l) : Follows (low ν o pk cx T index K i C) id (l.mapM fun j => (j, ·) <$> MoulinMajority.Sealed.OnBytes.Moves.keyOf i spare j (κ j)) (l'.mapM fun j => (j, ·) <$> keyOf i spare j (upRing ν κ j)) := by
      subst e; exact .mapM (fun j => (key_follows spare j (κ j)).map (k := (j, ·)) (k' := (j, ·)) fun _ => rfl) l'
    refine Follows.mapped (m e) fun l => ?_
    refine Eq.mp (congrArg _ (Hop.via_map ..)) (Follows.via (real_same i _ hedge x) fun z => ?_)
    rcases z with z | y
    exacts [ora_follows z, spot_follows κ y]
  | cts c => exact point_follows (.hash (.part _))
  | send s t j =>
    refine Follows.mapped (secretOf_follows hedge s) fun y => ?_
    exact Follows.mapped (coins_follows y t i j) fun m => encaps_follows j m
  | flow j h rid out R =>
    have run (k) {n n'} (e : n' = n) : Follows (low ν o pk cx T index K i C) id (MoulinMajority.Sealed.OnBytes.Moves.point (.keyed k (.run rid n))) (point (.keyed k (.run rid n'))) := e ▸ point_follows _
    have streams (k) {n n'} (e : n' = n) : Follows (low ν o pk cx T index K i C) (fun (y : MoulinMajority.PairStreams) (u : Use) => y u.down) (MoulinMajority.Sealed.OnBytes.Moves.point (.streams k n)) (point (.streams k n')) := by
      subst e; exact (point_follows (.streams k n')).forth (p' := point (.streams k n')) (u := fun y u => y (MoulinMajority.Use.up u)) fun y => funext fun u => congrArg y (use_up_down u)
    refine Follows.mapped (key_follows spare j h) fun k => Follows.mapped (run k (up_rising ..)) fun rk => Follows.mapped (streams rk (up_nums ..)) fun y =>
      Follows.mapped (pad_follows k rid (up_marks ..)) fun v => .pure (funext fun u => ?_)
    cases u <;> rfl
  | wide s th =>
    refine Follows.back (f := id) ?_ fun _ => rfl
    refine (secretOf_follows ..).next fun _ => (point_follows (.seeds ..)).next fun _ => (source_follows _).next fun _ => ?_
    exact (wide_follows _).map fun _ => rfl
  | context => exact (n _ _ _ rfl).elim

variable (ν o pk cx T index K i) (spare : Party G → Dig) (hedge : Dig)
/-- The answers to wishes at the table o. -/
def atTable (C : Finset (Party G)) : Wishes C where
  σ := MoulinMajority.Sealed.OnBytes.Moves.RealKem.Purse (G.static C) × MoulinMajority.Sealed.OnBytes.Moves.Making.Tops
  σ' := Purse G
  h x s := let r := Hop.eval (downTable ν o) (((x.real i spare hedge).serve (MoulinMajority.Sealed.OnBytes.Moves.RealKem.Purse.use K i) s.1).serve ((T.static index).serve pk cx) s.2); (r.1.1, r.1.2, r.2)
  h' x b := Hop.eval o (((x.real i spare hedge).serve (Purse.use (Making.gear K G) i) b).via (T.oracle pk cx))
  I s b := b = upPurse s.1 ∧ s.1.pk = pk ∧ Fills ν G cx s.2
theorem at_low (x s) : (atTable ν o pk cx T index K i spare hedge C).h x s = ev (low ν o pk cx T index K i C).h (x.real i spare hedge) s := (ev_low ..).symm
theorem at_low' (x b) : (atTable ν o pk cx T index K i spare hedge C).h' x b = ev (low ν o pk cx T index K i C).h' (x.real i spare hedge) b := (ev_low' ..).symm
theorem tied_at : Tied ν (atTable ν o pk cx T index K i spare hedge C) := fun x n => ⟨fun s b I => by
  have := (real_follows (o := o) (T := T) (index := index) (K := K) (i := i) spare hedge x n).1 s b I
  have e := ev_map (low ν o pk cx T index K i C).h' (downWish ν x) ((x.up ν).real i spare hedge) b
  rw [e, ← at_low, ← at_low'] at this
  exact this⟩
theorem knows_at {t parts} (h : Named ν o pk cx parts t) : Knows ν (atTable ν o pk cx T index K i spare hedge C) t parts := fun n => by
  cases t with
  | batch => exact (n rfl).elim
  | keygen ρ => exact .pure h
  | reshare S key ρ =>
    obtain ⟨u, hu, e⟩ := h
    have still : NoDraw (Making.valueMore (G := G) pk cx (.context parts key.committee ρ)) := by
      show NoDraw (Option.elim (Making.further pk cx (.context parts key.committee ρ)) _ _)
      cases Making.further pk cx (.context parts key.committee ρ) <;> exact fun _ => trivial
    rw [fixed_eval _ still] at hu
    have hu : Hop.eval o (Making.valueMore pk cx (.context parts key.committee ρ)) = u := (PMF.mem_support_pure_iff ..).1 (hu ▸ (PMF.mem_support_pure_iff ..).2 rfl)
    refine ⟨fun s b I => ?_⟩
    have l := low_oracle ν o pk cx T index K i (C := C) (.inr (.context parts key.committee ρ)) s
    have l' := low_oracle' ν o pk cx T index K i (C := C) (.inr (.context parts key.committee ρ)) b
    have a : ev (atTable ν o pk cx T index K i spare hedge C).h (MoulinMajority.Sealed.OnBytes.Moves.contextOf (.reshare S key ρ) parts) s = (List.ofFn ((low ν o pk cx T index K i C).h (.inl (.inr (.context parts key.committee ρ))) s).1,
      ((low ν o pk cx T index K i C).h (.inl (.inr (.context parts key.committee ρ))) s).2) := rfl
    have a' : ev (atTable ν o pk cx T index K i spare hedge C).h' (contextOf (MoulinMajority.Task.up (C := C) (.reshare S key ρ)) parts) b =
      (low ν o pk cx T index K i C).h' (.inl (.inr (.context parts key.committee ρ))) b := rfl
    rw [a, a', l, l', show Hop.eval o (T.oracle pk cx (.inr (.context parts key.committee ρ))) = u from hu, MoulinMajority.Sealed.OnBytes.Moves.Making.Site.serve]
    have v : Hop.eval o (Option.elim (Making.further pk cx (.context parts key.committee ρ)) _ _) = u := hu
    rw [up_context (C := C) (fun _ => [])] at v
    split_ifs with c
    · have q : MoulinMajority.Sealed.OnBytes.Moves.Making.further (G := G.static C) pk cx (fun _ => []) (.context parts key.committee ρ) = some (hashIn "task" parts) := by
        revert c; rw [MoulinMajority.Sealed.OnBytes.Moves.Making.further]; split_ifs; exacts [fun _ => rfl, nofun]
      rw [q] at v
      have v : o (.inr (.inl (hashIn "task" parts))) = u := (nth_self _).symm.trans v
      subst v
      refine ⟨(e.symm.trans (congrArg (fun y => ν ⟨y, key.committee, ρ⟩) (cut_two _).symm) :), I.1, I.2.1, I.2.2.1, fun x m => ?_⟩
      rcases List.mem_append.1 m with m | m
      · exact I.2.2.2 x m
      · cases List.mem_singleton.1 m
        exact (congrArg List.ofFn e).trans (List.take_append_drop ..).symm
    · have q : MoulinMajority.Sealed.OnBytes.Moves.Making.further (G := G.static C) pk cx (fun _ => []) (.context parts key.committee ρ) = none := by simpa using c
      rw [q] at v
      have w : Hop.eval (downTable ν o) (MoulinMajority.Sealed.OnBytes.Moves.Making.valueMore (G := G.static C) pk cx (fun _ => []) (.context parts key.committee ρ)) = fun k : Fin 62 => nth u (k + 2) := by
        show Hop.eval _ (Option.elim (MoulinMajority.Sealed.OnBytes.Moves.Making.further (G := G.static C) pk cx (fun _ => []) (.context parts key.committee ρ)) _ _) = _
        rw [q, ← v]; rfl
      rw [eval_map, w]
      exact ⟨(e.symm.trans (congrArg (fun y => ν ⟨y, key.committee, ρ⟩) (cut_two _).symm) :), I⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same
