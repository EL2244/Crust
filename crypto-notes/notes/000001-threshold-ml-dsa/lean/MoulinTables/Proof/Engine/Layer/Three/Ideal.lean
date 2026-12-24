import MoulinTables.Proof.Engine.Layer.Three.Flat

/-! # The program over the tables is the game with ideal pads -/
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinTables.Run.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Wire Opened Layer Common.Prog
open _root_.MoulinTables.Run.Frame
open Layers hiding lift turn
open MoulinCores.Run.Swap (lift aside_serve)
open MoulinCores (Chal)
open Local (leaves_bind leaves_true leaves_seq leaves_map leaves_map' leaves_ite leaves_via bind_leaves)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} (L : Layers V) (ν : Shares → PMF Pair)
variable (N : ℕ) (key : Key) (υ : F.Dg → F.Rounds) (W : Env V.Call (Outer.Ans V.O.Ans)) (κ : Keys L) {α β : Type}

/-- The wants from the tables, at the level of the code. -/
def tabled : (c : Low L ⊕ (scheme L ν).Want) → Frame.Code F L.Call L.Ans (Two (Low.Ans L) (Scheme.Want.Ans (scheme L ν)) c)
  | .inl c => call (R := Low.Ans L) c
  | .inr w => ((scheme L ν).ideal (.inr w)).via (emb L)
theorem mid_ideal (x : Mid L ν α) (u) : (x.serve (lift (low L W κ)) u).via (scheme L ν).ideal = (x.via (tabled L ν)).serve (low L W κ) u := by
  rw [via_serve, serve_via]
  congr 1; funext c u
  rcases c with c | w
  · simp only [lift, tabled, via_via, via_call, serve_call, Scheme.ideal, via_self]
  · simp only [lift, tabled, via_map, via_call, serve_emb]
theorem up_tabled (x : Frame.Code F L.Call L.Ans α) : (up L ν x).via (tabled L ν) = x := by
  simp only [up, via_via, via_call, tabled, via_self]
/-- The keys that the translator keeps. -/
def cut (k : L.Rings) : L.Rings := fun j => (k j).map fun r l => if l ∈ C then r l else none
def toI (u : (F.Home × L.Rings) × Set p.Party × W.σ) : (L.Rings × F.Home) × Set p.Party × W.σ := ((cut L u.1.2, u.1.1), u.2)
/-- Who has drawn has keys, and who holds an item is honest and has keys. -/
def Inv (u : (F.Home × L.Rings) × Set p.Party × W.σ) : Prop :=
  (∀ j ∈ u.2.1, (u.1.2 j).isSome) ∧ ∀ j, ¬ Idle u.1.1.desk.book j → j ∈ p.preparers \ C ∧ (u.1.2 j).isSome

/-! ## Messages -/
def askC (z : L.Ask) : Prog (Cells L) (Cells.Ans L) z.Ans := call (R := Cells.Ans L) (.inl (.inl z))
theorem pads_emb (k : L.Ring) (j l) : L.pads L.ask k j l = (L.pads (askC L) k j l).via (emb L) := by
  simp only [pads, via_each]
  congr 1; funext i
  cases k i
  · rfl
  · simp only [Option.elim_some, via_map, askC, via_call, emb]
def padsK (k : Option L.Ring) (j : p.Party) (l : Label p) : Prog (Cells L) (Cells.Ans L) (p.Party → l.Msg F.R) := each p.N fun i =>
  if Hid C j i ∧ k.isSome then (fun v : Sym2 p.Party → l.Msg F.R => v s(j, i)) <$> call (R := Cells.Ans L) (.inr (.pads l))
  else (k.getD (fun _ => none) i).elim (pure 0) fun κ => L.pad l <$> askC L (.pad κ l s(j, i))
def sendK (m : Mine F.R) (k : Option L.Ring) (j : p.Party) (chals : List Chal) (A : Mat) (y : Pair) (l : Label p) :
    Prog (Cells L) (Cells.Ans L) (l.Msg F.R × (Fin 16 → Vec 5 Fq)) := do
  let pads ← padsK L k j l
  pure ((l.gather j fun O => m.term j chals A y l O + ∑ i ∈ O.erase j, signed j i (pads i), 0) + (← m.covers j chals l))
theorem send_tabled (m k j chals A y l) : (sendD L ν m k j chals A y l).via (tabled L ν) = (sendK L m k j chals A y l).via (emb L) := by
  simp only [sendD, sendK, via_bind, via_pure, up_tabled, covers_via (g := emb L) fun _ => rfl, padsD, padsK, via_each]
  congr 2; funext i
  split_ifs
  · simp only [want, via_call, tabled, Scheme.ideal]
  · rw [up_tabled]
    cases k.getD (fun _ => none) i
    · rfl
    · simp only [Option.elim_some, via_map, askC, via_call, emb]
def sendI (m : Mine F.R) (k : L.Ring) (j : p.Party) (chals : List Chal) (A : Mat) (y : Pair) (l : Label p) :
    Prog (Cells L) (Cells.Ans L) (l.Msg F.R × (Fin 16 → Vec 5 Fq)) :=
  m.send C j chals A y l >>= fun u => (fun pads => u + extra (C := C) j l pads) <$> L.pads (askC L) k j l
theorem gather_add (j : p.Party) (l : Label p) (f f' : Finset p.Party → l.Msg F.R) : l.gather j (fun O => f O + f' O) = l.gather j f + l.gather j f' := by
  cases l
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp only [Label.gather, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split_ifs <;> simp
  · rfl
  · refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => funext fun o => ?_))) <;>
      simp only [Label.gather, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split_ifs <;> simp
theorem send_fixed (g : (z : Cells L) → Cells.Ans L z) (m : Mine F.R) {k : L.Rings} {j} (hj : j ∉ C) (hk : (k j).isSome) (chals A y l) :
    fixed g (sendI L m ((cut L k).at j) j chals A y l) = fixed g (sendK L m (k j) j chals A y l) := by
  obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 hk
  let cell (o : Option L.Secret) (i : p.Party) : l.Msg F.R := o.elim 0 fun κ => L.pad l (g (.inl (.inl (.pad κ l s(j, i)))))
  have c (o : Option L.Secret) (i) : fixed g (o.elim (pure 0) fun κ => L.pad l <$> askC L (.pad κ l s(j, i))) = .pure (cell o i) := by
    cases o
    exacts [rfl, (fixed_map ..).trans (PMF.pure_map ..)]
  let t : Sym2 p.Party → l.Msg F.R := g (.inr (.pads l))
  have a : fixed g (L.pads (askC L) ((cut L k).at j) j l) = .pure fun i => cell (if i ∈ C then r i else none) i :=
    fixed_each g fun i => by simpa only [Rings.at, cut, e, Option.map_some, Option.getD_some] using c _ i
  have b : fixed g (padsK L (k j) j l) = .pure fun i => if Hid C j i then t s(j, i) else cell (r i) i := fixed_each g fun i => by
    simp only [e, Option.isSome_some, and_true, Option.getD_some]
    split_ifs
    exacts [(fixed_map ..).trans (PMF.pure_map ..), c _ i]
  simp only [sendI, sendK, Mine.send, fixed_bind, fixed_map, a, b, PMF.pure_bind, PMF.pure_map, look, fixed_call, fixed_pure, PMF.bind_bind]
  refine congrArg _ (funext fun w => congrArg PMF.pure ?_)
  rw [add_right_comm]
  refine congrArg (· + w) ?_
  rw [extra, Prod.mk_add_mk, add_zero, ← gather_add]
  congr 2; funext O
  rw [add_assoc]
  congr 1
  rw [← sum_filter_add_sum_filter_not (O.erase j) (· ∈ C), add_comm]
  congr 1
  · refine sum_congr (by ext i; simp; tauto) fun i h => ?_
    have := (mem_filter.1 h).2
    rw [if_pos this, if_neg fun d : Hid C j i => d.2.1 this]
  · refine sum_congr (by ext i; simp; tauto) fun i h => ?_
    rw [if_pos ⟨hj, (mem_filter.1 h).2, (mem_erase.1 (mem_filter.1 h).1).1⟩]

/-! ## Moves -/
theorem port_up (x : V.Game α) : (port (F := F) x).via (upV L) = port (L.lift x) := by
  simp only [port, Layers.lift, via_via, via_call, upV]
theorem forM_via {Q Q' ι : Type} {R : Q → Type} {R' : Q' → Type} (g : (c : Q) → Prog Q' R' (R c)) (f : ι → Prog Q R PUnit) (l : List ι) :
    (l.forM f).via g = l.forM fun i => (f i).via g := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.forM_eq_forM, List.forM_cons, via_bind] at ih ⊢; rw [ih]
theorem out_ideals (x : F.Turn C C' V.Post) (h : x.Stays) (s) :
    (out L x h).serve (ideals L ν N key υ) s = (turnWith ν N (keyedPorts V) key υ x s).via (upV L) := serve_call ..
theorem draw_up (j s) : (turnWith ν N (keyedPorts V) key υ (.draw j) s).via (upV L) = Frame.turn N L.ports key 0 (.draw j) s := by
  simp only [turnWith, Frame.turn, via_ite, via_pure, via_map, port_up]; rfl
theorem host_plain (x : F.Turn C C' L.Post) (a : L.Allows x) (hx : Plain x) (d : ∀ j, x ≠ .draw j) (k s) :
    hostI L ν N key υ (.inr ⟨x, a⟩) (k, s) = (fun r => (r.1, k, r.2)) <$> Frame.turn N L.ports key 0 x s := by
  rcases x with z | _ | _ | _ | j | ⟨j, x⟩ | ⟨j, n⟩ | _ | _ | _ | z | z <;> first | exact hx.elim | exact (d _ rfl).elim | skip
  all_goals simp only [hostI, relay, serve_map, Functor.map_map]
  rotate_right
  · simp only [own, serve_call, ideals, Frame.turn, Functor.map_map]; rfl
  all_goals refine congrArg _ ((out_ideals L ν N key υ _ _ s).trans ?_)
  · simp only [turnWith, Frame.turn, via_map, look, via_call, upV]
  · simp only [turnWith, Frame.turn, via_ite, via_pure, via_bind, forM_via, port_up]; rfl
  · simp only [turnWith, Frame.turn, via_ite, via_pure, via_map, port_up]
    refine if_congr Iff.rfl (congrArg (· <$> _) (funext fun b => ?_)) rfl
    cases b <;> cases x <;> rfl
  · simp only [turnWith, Frame.turn]
    cases s.runs j n
    · rfl
    · simp only [Option.elim_some, via_map, port_up]; rfl
  · rfl
  · simp only [turnWith, Frame.turn, via_map, port_up]; rfl
theorem turn_plain (x : F.Turn C C' L.Post) (hx : Plain x) (d : ∀ j, x ≠ .draw j) (k s) :
    turnD L ν N key x (s, k) = (fun r => (r.1, r.2, k)) <$> up L ν (Frame.turn N L.ports key 0 x s) := by
  cases x <;> first | exact hx.elim | exact (d _ rfl).elim | rfl
theorem each_still {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {h : (c : Q) → σ → Prog Q' R' (R c × σ)} {n : ℕ} {f : Fin n → Prog Q R α}
    {g : Fin n → Prog Q' R' α} {s : σ} (e : ∀ i, (f i).serve h s = (·, s) <$> g i) : (each n f).serve h s = (·, s) <$> each n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each_succ, serve_seq, e 0, bind_map_left, serve_pure, map_bind, map_pure, ih fun i => e i.succ]
theorem reads_ideals (j s) : (each p.N fun l => out L (.engine (.stream j (pair j l) L.label))).serve (ideals L ν N key υ) s = (·, s) <$> reading L j := by
  have o (l s) : (out L (.engine (.stream j (pair j l) L.label))).serve (ideals L ν N key υ) s =
      (·, s) <$> port (F := F) (L.lift (V.top (.stream j (pair j l) L.label))) := by
    refine (out_ideals L ν N key υ _ _ s).trans ?_
    simp only [turnWith, Frame.turn, via_map, port_up]; rfl
  exact each_still fun l => o l s
theorem padded_ideals (k : L.Ring) (j l u s) : (padded L k j (some ⟨l, u⟩)).serve (ideals L ν N key υ) s =
    (fun pads => (some ⟨l, u + extra (C := C) j l pads⟩, s)) <$> (L.pads (askC L) k j l).via (emb L) := by
  have : L.pads (own L) k j l = (L.pads call k j l).via (own L) := by
    simp only [pads, via_each]
    congr 1; funext i; cases k i
    exacts [rfl, by simp only [Option.elim_some, via_map, via_call]]
  have e : L.pads L.ask k j l = (L.pads call k j l).via L.ask := by
    simp only [pads, via_each]
    congr 1; funext i; cases k i
    exacts [rfl, by simp only [Option.elim_some, via_map, via_call]]
  rw [padded, serve_map, this, MoulinCores.Run.Swap.serve_quiet (g := own L) (L := ideals L ν N key υ) (g' := L.ask) fun _ _ => serve_call .., ← e, pads_emb, Functor.map_map]

end MoulinTables.Run.Keyed
