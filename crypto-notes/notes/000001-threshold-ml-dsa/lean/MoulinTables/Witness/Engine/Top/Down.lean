import MoulinTables.Witness.Engine.Top.Plan

/-! # After the batch the topmost game makes the moves of the game on messages, in three rounds -/
noncomputable section
namespace MoulinTables
open Common
theorem Forest.via_digests {Tag D Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {h : Tag → List D → Prog Q R D} {φ : (x : Q) → Prog Q' R' (R x)}
    {nd : Tag → List D → D} (e : ∀ t ds, (h t ds).via φ = pure (nd t ds)) (f : Forest Tag) : (f.digests h).via φ = pure (f.eval nd) := by
  induction f with
  | nil => rfl
  | cons t b r ih₁ ih₂ => rw [Forest.digests, via_bind, ih₁, pure_bind, via_bind, e, pure_bind, via_map, ih₂]; rfl
theorem Forest.law_digests {Tag D Q σ : Type} {R : Q → Type} {h : Tag → List D → Prog Q R D} {K : (x : Q) → σ → PMF (R x × σ)} {s : σ}
    {nd : Tag → List D → D} (e : ∀ t ds, lawWith K (h t ds) s = .pure (nd t ds, s)) (f : Forest Tag) : lawWith K (f.digests h) s = .pure (f.eval nd, s) := by
  induction f with
  | nil => rfl
  | cons t b r ih₁ ih₂ => rw [Forest.digests, lawWith_seq, ih₁, PMF.pure_bind, lawWith_seq, e, PMF.pure_bind, lawWith_map, ih₂, PMF.pure_map]; rfl

namespace Run.Top
open Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Wire Wire.Witness Wire.Clerk Opened Forest
open _root_.MoulinTables.Run.Frame Honest
variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {V : Build (F.setting ∅ C')} {L : Layers V} {G : Digests L} {α : Type}
  {H : Bytes → Out} {a : (z : L.Ask) → z.Ans} {b : (z : Digests.Ask L) → G.Ans z} {g₀ g : (z : Wire.Table F.R) → z.Val}

variable (G H a b g₀) in
/-- The answers of `plain`. -/
def filledIn : (c : ((L.Call ⊕ Digests.Ask L) ⊕ Bytes) ⊕ Wire.Table F.R) → V.Game (Two (Two (Two L.Ans G.Ans) fun _ => Out) Table.Val c)
  | .inl (.inl (.inl (.inl c))) => call c | .inl (.inl (.inl (.inr z))) => pure (a z) | .inl (.inl (.inr z)) => pure (b z)
  | .inl (.inr z) => pure (H z) | .inr z => pure (g₀ z)
theorem plain_eq (m : G.Code α) : plain G H a b g₀ m = m.via (filledIn G H a b g₀) := by
  rw [plain]; congr 1
theorem filledIn_ask (z : Digests.Ask L) : (G.ask z).via (filledIn G H a b g₀) = pure (b z) := rfl
theorem filledIn_upon (u : Digests.Use L) (f : Forest F.Tag) : (G.upon u f).via (filledIn G H a b g₀) = pure (valueOn G b u f) := by
  unfold Digests.upon
  rw [via_bind, via_digests (nd := fun t ds => b (.inl t, ds)) (fun _ _ => filledIn_ask _), pure_bind]; rfl
variable (G H a b g₀) in
/-- The calls of `Engine/Layered`, through digests and under the functions. -/
def routed (c : (L.Call ⊕ Bytes) ⊕ Wire.Table F.R) : V.Game (Two (Two L.Ans fun _ => Out) Table.Val c) := (G.route c).via (filledIn G H a b g₀)
theorem routed_hash (z : Wire.Hash F.R) : routed G H a b g₀ (.inr (.hash z)) = pure (hashOf G b z) := by
  cases z <;> exact filledIn_upon ..
theorem routed_pad (κ : Sym2 p.Party → L.Secret) (l : Label p) (e) :
    (L.pad l <$> L.ask (.pad (κ e) l e)).via (routed G H a b g₀) = pure (padsOf G a b κ l e) := by
  have one (z : L.Ask) : (L.ask z).via (routed G H a b g₀) = routed G H a b g₀ (.inl (.inl (.inr z))) := via_call ..
  rw [via_map, one]
  cases l with
  | commit n => rfl
  | list l => rw [routed, Digests.route, via_map, filledIn_upon]; rfl
  | step v => rw [routed, Digests.route, via_map, filledIn_upon]; rfl
theorem via_all {X Q β : Type} {W : X → Type} {B : Q → Type} {f : (x : X) → Prog Q B (W x)} {k : ℕ} {c : Fin k → Prog X W β} {v : Fin k → β}
    (hc : ∀ i, (c i).via f = pure (v i)) : (each k c).via f = pure v := by
  induction k with
  | zero => exact congrArg Prog.ret (Subsingleton.elim _ _)
  | succ k ih => rw [each_succ, via_bind, hc, pure_bind, via_bind, ih fun i => hc i.succ, pure_bind, via_pure]; exact congrArg pure (Fin.cons_self_tail v)
/-- Covers read streams alone. -/
theorem covers_via {X Q : Type} {W : X → Type} {B : Q → Type} {f f' : (x : X ⊕ Wire.Table F.R) → Prog Q B (Two W Table.Val x)}
    (e : ∀ z, f (.inr (.hash z)) = f' (.inr (.hash z))) (m : Mine F.R) (j chals l) : (m.covers (Y := W) j chals l).via f = (m.covers j chals l).via f' := by
  cases l with
  | step v => simp only [Mine.covers, via_bind, via_each, via_ite, via_map, look, via_call, e, via_pure]
  | _ => rfl

variable {ε : ℝ} {key : Key} {W : Vault p} {Y : Named F.R} {κ : Sym2 p.Party → L.Secret} {k : L.Rings}
theorem routed_send (hR : F.R.Ok ε) (full : Full k κ) (hh : ∀ z, g (.hash z) = hashOf G b z) (hp : ∀ l, shifted C'.1 g Y (.pads l) = padsOf G a b κ l)
    {j} (hj : j ∈ p.preparers) {m m₀ : Mine F.R} (h : Holds C'.1 key W g j m₀) (mv : Moved C'.1 Y j m m₀) (A chals y) {l : Label p} (z : ZeroLabel l) (am : Among j l) :
    (L.send m (k.at j) j chals A y l).via (routed G H a b g₀) = pure (sentAt g ∅ C'.1 ⟨Honest.bare A chals, values key W, 0, fun _ => y⟩ j l) := by
  let f' : (c : (L.Call ⊕ Bytes) ⊕ Wire.Table F.R) → V.Game (Two (Two L.Ans fun _ => Out) Table.Val c) := fun
    | .inl c => routed G H a b g₀ (.inl c) | .inr z => pure (shifted C'.1 g Y z)
  rw [← via_moved (W := Two L.Ans fun _ => Out) (f := f') hR C'.2 h mv A chals (fun _ => rfl) y z am 0, Layers.send, Mine.send, via_bind, via_bind, Layers.pads,
    via_all (v := fun i => if i = j then 0 else padsOf G a b κ l s(j, i)) fun i => ?_, pure_bind, show (look (.pads l)).via f' = pure (padsOf G a b κ l) from
      (via_call ..).trans (congrArg pure (hp l)), pure_bind, via_bind, via_bind,
    covers_via (f' := f') fun z => (routed_hash z).trans (congrArg pure (hh z).symm)]
  · congr 1; funext c
    rw [via_pure, via_pure]
    congr 4; funext O
    rw [sdiff_empty]
    exact congrArg _ (sum_congr rfl fun i hi => congrArg _ (if_neg (ne_of_mem_erase hi)))
  · rw [Layers.Rings.at, full j hj, Option.getD_some]
    split_ifs
    exacts [rfl, routed_pad κ l _]

section Moves
variable {σ : Type} {h : (c : V.Call) → σ → PMF (c.Ans V.O.Ans × σ)} {N : ℕ} {u : σ} {s : F.Home}
theorem step_call (x : Bytes ⊕ Digests.Move L) (t) : step G H a b g₀ h N key x (t, u) =
    (lawWith h ((answer G N key x t).via (filledIn G H a b g₀)) u).map fun r => (r.1.1, r.1.2, r.2) := by
  rw [step, Common.under, plain_eq]
theorem law_move (x : F.Turn ∅ C' L.Post) (hx) (t) : lawWith (step G H a b g₀ h N key) (move G x hx) (t, u) =
    (lawWith h ((G.turn N key x t).via (filledIn G H a b g₀)) u).map fun r => (r.1.1, r.1.2, r.2) := by
  rw [move, lawWith_call, step_call]; rfl
theorem law_raw (hk : s.desk.book.key ≠ none) (z : Digests.Ask L) :
    lawWith (step G H a b g₀ h N key) (raw G z) ((s, k), u) = .pure (b z, (s, k), u) := by
  rw [raw, lawWith_call, step_call]
  rcases z with ⟨_ | _ | _ | _ | _, _⟩
  case inr.shift => rw [answer, if_neg hk]; exact PMF.pure_map ..
  all_goals exact PMF.pure_map ..
theorem law_upon (hk : s.desk.book.key ≠ none) (x : Digests.Use L) (f : Forest F.Tag) :
    lawWith (step G H a b g₀ h N key) (upon G x f) ((s, k), u) = .pure (valueOn G b x f, (s, k), u) := by
  unfold upon
  rw [lawWith_seq, law_digests (nd := fun t ds => b (.inl t, ds)) (fun _ _ => law_raw hk _), PMF.pure_bind]
  exact law_raw hk _
theorem law_fixed {Z : Type} {A : Z → Type} (ans : (z : Z) → A z) (c : Prog Z A α) :
    lawWith h (c.via fun z => (pure (ans z) : V.Game _)) u = (fixed ans c).map (·, u) :=
  Specified.Witness.still_via h (o := fun _ => false) (fun _ _ => rfl) (.none c 0)

variable {y : p.Party → Pair} {seed : p.Party → L.Seed}
/-- One move. -/
theorem down_move (hR : F.R.Ok ε) (full : Full k κ) (hh : ∀ z, g (.hash z) = hashOf G b z) (hp : ∀ l, shifted C'.1 g Y (.pads l) = padsOf G a b κ l)
    (hs : ∀ x j, a (.seed x j 0) = seed j) (i : Shifted C' key W g Y s) (hy : ∀ j, y j = L.noise (a (.stream (seed j))) ((s.mine j).shares j 0))
    {x : Bytes ⊕ Move F.R} (hx : After x) :
    lawWith (step G H a b g₀ h N key) ((lateOn _ _ x).via (toTop G)) ((s, k), u) =
      (wireAt H g key C'.1 N W y (shiftOf G b) x s.desk).map (fun r => (r.1, ({ s with desk := r.2 }, k), u)) ∧
    ∀ r ∈ (wireAt H g key C'.1 N W y (shiftOf G b) x s.desk).support, Shifted C' key W g Y { s with desk := r.2 } := by
  have hk : s.desk.book.key ≠ none := by rw [i.book.key]; nofun
  have fin {x : Bytes ⊕ Move F.R} {l : PMF (Two (fun _ => Out) Move.Reply x × (F.Home × L.Rings) × σ)} {l' : PMF (Two (fun _ => Out) Move.Reply x × Desk F.R)} (r D)
      (i' : Shifted C' key W g Y { s with desk := D }) (e : l = .pure (r, ({ s with desk := D }, k), u)) (e' : l' = .pure (r, D)) :
      l = l'.map (fun r => (r.1, ({ s with desk := r.2 }, k), u)) ∧ ∀ r ∈ l'.support, Shifted C' key W g Y { s with desk := r.2 } := by
    subst e e'
    exact ⟨by rw [PMF.pure_map], fun r hr => by rw [(PMF.mem_support_pure_iff ..).1 hr]; exact i'⟩
  rcases x with z | z | ⟨j, n⟩ | ⟨j, n, l, c⟩ | ⟨x, named⟩
  · refine fin (H z) s.desk i ?_ (PMF.pure_map ..)
    rw [lateOn, askOn, via_call, toTop, lawWith_call, step_call]; exact PMF.pure_map ..
  · refine fin (g (.hash z)) s.desk i ?_ (PMF.pure_map ..)
    rw [lateOn, askOn, via_call, hh]
    cases z <;> exact law_upon hk ..
  · rw [lateOn, askOn, via_call, toTop]
    erw [law_move]
    rw [wireAt]
    dsimp only [Digests.turn]
    rw [Layers.turn]
    split_ifs with c c'
    rotate_left 2
    · refine fin (x := .inr (.commit j n)) none s.desk i ?_ rfl
      exact PMF.pure_map ..
    all_goals
      obtain ⟨hj, z⟩ := i.book.marks j (.attempt n) (by simp [c.1.1])
      obtain rfl : n = 0 := by simpa [Honest.Zeroed] using z
      obtain ⟨m₀, hm, mv⟩ := i.holds j hj
      rw [i.setting]
      erw [fixed_send g ∅ C'.1 ⟨Honest.bare key.1.2 [], values key W, 0, fun _ => y j⟩ H j (.commit 0)]
      refine fin (x := .inr (.commit j 0)) _ _ ?_ ?_ (PMF.pure_map ..)
      · exact ⟨⟨i.book.key, i.book.made, i.book.marks, i.book.lists⟩, i.sized, i.named, i.holds⟩
      rw [via_via]
      change (lawWith h (Prog.via (routed G H a b g₀) _) u).map _ = _
      rw [via_bind, via_sample, lawWith_sample_seq, PMF.map_bind]
      refine (congrArg _ (funext fun w => ?_)).trans (PMF.bind_const ..)
      have one (z : L.Ask) : (L.ask z).via (routed G H a b g₀) = routed G H a b g₀ (.inl (.inl (.inr z))) := via_call ..
      rw [via_bind, one, show routed G H a b g₀ (.inl (.inl (.inr (.seed w j 0)))) = pure (seed j) from by rw [← hs w j]; rfl, pure_bind, via_bind, one,
        show routed G H a b g₀ (.inl (.inl (.inr (.stream (seed j))))) = pure (a (.stream (seed j))) from rfl, pure_bind, via_bind, ← hy,
        routed_send hR full hh hp hj hm mv _ _ _ (l := .commit 0) rfl trivial, pure_bind]
      exact PMF.pure_map ..
  · have e := wire_show H g key ∅ C'.1 N j n l c s.desk W
    rw [Clerk.play, lawWith_call] at e
    have top : lawWith (step G H a b g₀ h N key) ((lateOn _ _ (.inr (.show j n l c))).via (toTop G)) ((s, k), u) =
        .pure (let r := if ∃ κ ∈ s.desk.kitAt j n l, c = (s.mine j).accept κ then
          (True, { s with desk := { s.desk with book := still ∅ univ N s.desk.book (.reclaim j n l) } }) else (False, s); (r.1, (r.2, k), u)) := by
      rw [lateOn, askOn, via_call, toTop]; erw [law_move]; exact PMF.pure_map ..
    rw [top, show wireAt H g key C'.1 N W y (shiftOf G b) (.inr (.show j n l c)) s.desk = _ from congrArg (PMF.map _) e]
    cases d : s.desk.kitAt j n l with
    | none => exact fin False s.desk i (by rw [if_neg (by simp)]) (PMF.pure_map ..)
    | some n' =>
      obtain ⟨o, ho, ek⟩ := Option.bind_eq_some_iff.1 d
      obtain ⟨hj, z⟩ := i.book.lists j n o ho
      obtain rfl : n' = 0 := by split_ifs at ek; exact (Option.some.inj ek).symm.trans (position_zero z l).2
      have acc : (s.mine j).accept 0 = ({} : Named F.R).accept C'.1 (g (.kitKeys 0)) j := by
        obtain ⟨m₀, hm, mv⟩ := i.holds j hj
        rw [mv]; simp only [Mine.accept, hm.seeds.2.2.1]; rfl
      rw [Option.elim_some, i.named, ← acc]
      by_cases q : c = (s.mine j).accept 0
      · have st : Book.step ∅ univ N (.reclaim j n l) s.desk.book = pure ((), still ∅ univ N s.desk.book (.reclaim j n l)) := by
          simp only [still, Book.step, i.book.key, Book.act]; rfl
        have ok := (act_keeps i.book ∅ univ N (x := .reclaim j n l) trivial).2
        have ok' := act_sized i.sized key.pub ∅ univ N (x := .reclaim j n l) trivial
        rw [← step_eq i.book.key, st] at ok ok'
        refine fin True { s.desk with book := still ∅ univ N s.desk.book (.reclaim j n l) } ⟨ok.1, ok'.1, i.named, i.holds⟩ (by rw [if_pos ⟨0, rfl, q⟩]) ?_
        rw [if_pos q, st, lawWith_pure, PMF.pure_map, PMF.pure_map]
      · exact fin False s.desk i (by rw [if_neg (by simpa using q)]) (by rw [if_neg q]; exact PMF.pure_map ..)
  · have late : Frame.Late x := hx
    let ans : (z : Bytes ⊕ Ask p) → Two (fun _ => Out) Ask.Reply z := fun | .inl z => H z | .inr (.plus κ l i) => shiftOf G b (κ, l, i) | .inr z => blank z
    by_cases pl : ∃ t l n, x = .plus t l n
    · obtain ⟨t, l, n, rfl⟩ := pl
      refine fin (shiftOf G b (t, l, n), none) s.desk i ?_ ?_
      · rw [lateOn, askOn, via_call, toTop, lawWith_map, law_upon hk]; exact PMF.pure_map ..
      · rw [wireAt, if_pos (by trivial), step_eq i.book.key]; exact PMF.pure_bind ..
    have al : Digests.Allows L (.late x) := ⟨trivial, by cases x <;> first | trivial | exact pl ⟨_, _, _, rfl⟩⟩
    have top : (lateOn (p.Party → F.Mac) (fun z : F.Mail ∅ C' => Call.Ans _ z.call) (.inr (.call x named))).via (toTop G) = move G (.late x) al := by
      rw [lateOn, askOn, via_call]
      cases x <;> first | exact dif_pos al | exact (pl ⟨_, _, _, rfl⟩).elim
    rw [top, law_move, wireAt, Digests.turn]
    by_cases ad : s.desk.Admits x
    swap
    · rw [if_neg ad, if_neg fun c => ad c.2]
      refine fin (x := .inr (.call x named)) _ s.desk i ?_ rfl
      exact PMF.pure_map ..
    have kp := act_keeps i.book ∅ C'.1 N (x := x) (by cases x <;> first | exact late.elim | trivial)
    have kq := act_sized i.sized key.pub ∅ C'.1 N (x := x) (by cases x <;> first | exact late.elim | trivial)
    rw [← step_eq i.book.key] at kp kq
    have facts (o) (ho : o ∈ (fixed ans (Book.step ∅ C'.1 N x s.desk.book)).support) :
        Shifted C' key W g Y { s with desk := { s.desk with book := o.2 } } ∧ (s.desk.note (fun _ => {}) o.2 x o.1).1 = { s.desk with book := o.2 } ∧
        ∀ m ∈ (s.desk.note (fun _ => {}) o.2 x o.1).2, (m.1 ∈ p.preparers ∧ ZeroLabel m.2.1) ∧ Among m.1 m.2.1 := by
      obtain ⟨nb, tk⟩ := Specified.Witness.fixed_leaves ans kp.2 o ho
      obtain ⟨ns, -⟩ := Specified.Witness.fixed_leaves ans kq o ho
      obtain ⟨r, D⟩ := o
      refine ⟨⟨nb, ns, i.named, i.holds⟩, ?_⟩
      dsimp only at nb tk ns ⊢
      cases x
      case list => cases r; exacts [⟨rfl, fun _ hm => nomatch hm⟩, ⟨rfl, fun m hm => by cases hm; exact ⟨tk, trivial⟩⟩]
      case step => cases r; exacts [⟨rfl, fun _ hm => nomatch hm⟩, ⟨rfl, fun m hm => by
        obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 hm; exact ⟨nb.lists _ _ o ho, ns _ _ o ho⟩⟩]
      all_goals first | exact late.elim | exact ⟨rfl, fun _ hm => nomatch hm⟩
    have sent (D : Desk F.R) (i' : Shifted C' key W g Y { s with desk := D }) (j l chals) :
        fixed (oracles H g) (send ∅ C'.1 (D.setting chals) (values key W) 0 j l) = .pure (sentAt g ∅ C'.1 ⟨Honest.bare key.1.2 chals, values key W, 0, fun _ => 0⟩ j l) := by
      rw [show D.setting chals = _ from i'.setting chals]
      exact fixed_send g ∅ C'.1 ⟨Honest.bare key.1.2 chals, values key W, 0, fun _ => 0⟩ H j l
    rw [if_pos ad, if_pos ⟨late, ad⟩]
    refine ⟨?_, fun r hr => ?_⟩
    · rw [via_bind, via_via, lawWith_seq, show (fun z => Prog.via (filledIn G H a b g₀) _) = fun z => (pure (ans z) : V.Game _) from funext fun z => ?_,
        law_fixed, PMF.bind_map, PMF.map_bind, PMF.map_bind]
      · refine bind_congr_support _ fun o ho => ?_
        obtain ⟨i', n₁, nt⟩ := facts o ho
        obtain ⟨r, D⟩ := o
        simp only [comp_apply] at n₁ nt ⊢
        rcases e : s.desk.note (fun _ => {}) D x r with ⟨D', _ | ⟨j, l, chals⟩⟩ <;> simp only [e] at n₁ nt ⊢ <;> subst n₁
        · rw [PMF.pure_map]; exact PMF.pure_map ..
        · obtain ⟨⟨hj, z⟩, am⟩ := nt _ rfl
          obtain ⟨m₀, hm, mv⟩ := i.holds j hj
          rw [sent _ i', via_map, via_via]
          erw [routed_send hR full hh hp hj hm mv _ _ _ z am]
          rw [PMF.pure_map, PMF.pure_map]
          exact PMF.pure_map ..
      · rcases z with z | z
        · rfl
        · cases z <;> first | rfl | exact filledIn_upon ..
    · obtain ⟨o, ho, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain ⟨i', n₁, -⟩ := facts o ho
      rcases e : s.desk.note (fun _ => {}) o.2 x o.1 with ⟨D', _ | ⟨j, l, chals⟩⟩ <;> simp only [e] at n₁ hr <;> subst n₁
      · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact i'
      · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        exact i'
end Moves

theorem down : Down := by
  intro p F C' V L G N ε H a b g₀ g σ α h key s k u κ W Y seed P _ hR hs full hm hh hp hd hP
  have i : Shifted C' key W g Y s := ⟨hs ▸ filled_narrowed, by rw [hs]; nofun, fun y => by rw [hs]; rfl, hm⟩
  generalize hy : (fun j => L.noise (a (.stream (seed j))) ((s.mine j).shares j 0)) = y
  replace hy (j) := (congrFun hy j).symm
  clear hs hm
  induction P generalizing s with
  | ret c => exact (PMF.pure_map ..).trans (PMF.pure_map (fun r : α × Desk F.R => (r.1, r.2, u)) (c, s.desk)).symm
  | draw l f ih =>
    refine (PMF.map_bind ..).trans ((bind_congr_support l fun c hc => ih c s (hP c hc) i hy).trans (PMF.map_bind ..).symm)
  | ask x f ih =>
    obtain ⟨e, ok⟩ := down_move (N := N) (H := H) (g₀ := g₀) (h := h) (u := u) hR full hh hp hd i hy hP.1
    erw [via_bind, lawWith_seq]
    rw [e, PMF.bind_map, PMF.map_bind]
    show _ = ((wireAt H g key C'.1 N W y _ x _).bind _).map _
    rw [PMF.map_bind]
    exact bind_congr_support _ fun r hr => ih _ _ (hP.2 _) (ok r hr) hy

end Run.Top
end MoulinTables
