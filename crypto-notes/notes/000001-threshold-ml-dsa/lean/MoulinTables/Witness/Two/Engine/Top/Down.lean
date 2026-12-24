import MoulinTables.Witness.Two.Engine.Top.Plan
import MoulinTables.Witness.Two.Engine.Honest.Mirror

/-! # After the batch the moves in the topmost game are those of the game on messages -/
noncomputable section
namespace MoulinTables.Two.Run.Top
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened Forest
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Wire.Witness _root_.MoulinTables.Two.Wire.Clerk
open _root_.MoulinTables.Two.Run.Frame Honest Honest.Mirror
namespace Lower

section General
variable {Tag D Q Q' σ β : Type} {R : Q → Type} {R' : Q' → Type} {h : Tag → List D → Prog Q R D} {nd : Tag → List D → D}
theorem via_digests {k : (c : Q) → Prog Q' R' (R c)} (e : ∀ t ds, (h t ds).via k = pure (nd t ds)) (f : Forest Tag) :
    (f.digests h).via k = pure (f.eval nd) := by
  induction f with
  | nil => rfl
  | cons t b r ib ir => rw [digests, via_bind, ib, pure_bind, via_bind, e, pure_bind, via_map, ir]; rfl
theorem law_digests {K : (c : Q) → σ → PMF (R c × σ)} {s : σ} (e : ∀ t ds, lawWith K (h t ds) s = .pure (nd t ds, s)) (f : Forest Tag) :
    lawWith K (f.digests h) s = .pure (f.eval nd, s) := by
  induction f with
  | nil => rfl
  | cons t b r ib ir => rw [digests, lawWith_seq, ib, PMF.pure_bind, lawWith_seq, e, PMF.pure_bind, lawWith_map, ir, PMF.pure_map]; rfl
theorem via_many {k : (c : Q) → Prog Q' R' (R c)} {n : ℕ} {c : Fin n → Prog Q R β} {a : Fin n → β} (hc : ∀ i, (c i).via k = pure (a i)) :
    (each n c).via k = pure a := by
  induction n with
  | zero => exact congrArg Prog.ret (Subsingleton.elim _ _)
  | succ n ih => rw [each_succ, via_bind, hc, pure_bind, via_bind, ih fun i => hc i.succ, pure_bind, via_pure]; exact congrArg pure (Fin.cons_self_tail a)
theorem fixed_keeps {P : β → Prop} (g : (z : Q) → R z) {q : Prog Q R β} (hq : Leaves P q) : ∀ a ∈ (fixed g q).support, P a := by
  induction q with
  | ret x => intro a ha; rwa [(PMF.mem_support_pure_iff _ _).1 ha]
  | draw l k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (hq b) a hb
  | ask z k ih => exact ih _ (hq _)
end General

variable {p : Profile} {F : Frame p} {C' : Sets p.Party p.f} {V : Build (F.setting ∅ C')} {L : Layers V} {G : Digests L} {N : ℕ} {ε : ℝ} {H : Bytes → Out}
  {a : (z : L.Ask) → z.Ans} {b : (z : Digests.Ask L) → G.Ans z} {g₀ g g' : (z : Wire.Table F.R) → z.Val} {σ α : Type}
  {h : (c : V.Call) → σ → PMF (c.Ans V.O.Ans × σ)} {key : Key} {k : L.Rings} {u : σ} {κ : Sym2 p.Party → L.Secret} {W : Vault p} {n : Name}
  {Y : Cell p → p.Party → F.R.K} {first : p.Party → L.First}

/-! ## Honest code under the functions -/
theorem plain_ask (z) : plain G H a b g₀ (G.ask z) = pure (b z) := rfl
theorem plain_digests (f : Forest F.Tag) : plain G H a b g₀ (f.digests fun t ds => G.ask (.inl t, ds)) = pure (f.eval fun t ds => b (.inl t, ds)) :=
  via_digests (fun _ _ => rfl) f
theorem plain_upon (v f) : plain G H a b g₀ (G.upon v f) = pure (valueOn G b v f) := by
  have := plain_digests (H := H) (a := a) (b := b) (g₀ := g₀) f
  rw [plain] at this
  exact (via_bind ..).trans (by rw [this]; rfl)
variable (G H a b g₀) in
/-- The answers to the calls of the code on layers. -/
def low (c : (L.Call ⊕ Bytes) ⊕ Wire.Table F.R) : V.Game (Two (Two L.Ans fun _ => Out) Table.Val c) := plain G H a b g₀ (G.route c)
theorem plain_route (x : F.Code L.Call L.Ans α) : plain G H a b g₀ (x.via G.route) = x.via (low G H a b g₀) := via_via ..
theorem low_hash (z : Wire.Hash F.R) : (look (A := Two L.Ans fun _ => Out) (.hash z)).via (low G H a b g₀) = pure (hashOf G b g₀ z) := by
  refine (via_call ..).trans ?_
  cases z <;> first | exact plain_upon .. | rfl
theorem low_pad (e : Sym2 p.Party) (l : Label p) : (L.pad l <$> L.ask (.pad (κ e) l e)).via (low G H a b g₀) = pure (padsOf G a b κ l e) := by
  have one (v f) {γ : Type} (φ : Digests.Use.Val G v → γ) : plain G H a b g₀ (φ <$> G.upon v f) = pure (φ (valueOn G b v f)) := by
    have := plain_upon (H := H) (a := a) (b := b) (g₀ := g₀) v f
    rw [plain] at this ⊢
    rw [via_map, this]; rfl
  rw [via_map]
  cases l with
  | commit m => rfl
  | list l => exact congrArg (_ <$> ·) ((bind_pure _).trans (one ..))
  | step v => exact congrArg (_ <$> ·) ((bind_pure _).trans (one ..))
variable (κ) in
/-- The keys of a party. -/
abbrev ring (j : p.Party) : L.Ring := fun l => if l = j then none else some (κ s(j, l))
theorem low_pads (j l) : (L.pads L.ask (ring κ j) j l).via (low G H a b g₀) = pure fun i => if i = j then 0 else padsOf G a b κ l s(j, i) :=
  via_many fun i => by
    by_cases e : i = j
    · simp only [ring, if_pos e]; rfl
    · simp only [ring, if_neg e]; exact low_pad ..
theorem low_parts (j m) : (L.parts L.ask (ring κ j) j m).via (low G H a b g₀) = pure fun x l c =>
    if x = j then (if l = j then 0 else a (.part (κ s(j, l)) m j l c)) else if l = j then a (.part (κ s(j, x)) m x j c) else (0 : F.R.K) := by
  have both (l x y : p.Party) : ((ring κ j l).elim (pure 0) fun e => do
      let s : F.R.K ← L.ask (.part e m x y false); let t : F.R.K ← L.ask (.part e m x y true); pure fun c => if c then t else s : F.Code L.Call L.Ans (Bool → F.R.K)).via
        (low G H a b g₀) = pure fun c => if l = j then (0 : F.R.K) else a (.part (κ s(j, l)) m x y c) := by
    by_cases e : l = j
    · simp only [ring, if_pos e]; rfl
    · simp only [ring, if_neg e]
      refine congrArg Prog.ret ?_
      funext c; cases c <;> rfl
  unfold Layers.parts
  dsimp only
  rw [via_bind, via_many fun l => both l j l, pure_bind, via_bind, via_many fun x => both x x j, pure_bind, via_pure]
  refine congrArg Prog.ret ?_
  funext x l c
  by_cases e : x = j
  · simp only [if_pos e]
  · simp only [if_neg e]; split_ifs <;> rfl
/-- A message on layers is the message on tables. -/
theorem low_send (hh : ∀ z, g' (.hash z) = hashOf G b g₀ z) (hp : ∀ l, g' (.pads l) = padsOf G a b κ l) (m : Mine F.R) (j chals t A y l) :
    (L.send m (ring κ j) j chals t A y l).via (low G H a b g₀) = (m.send (Y := Two L.Ans fun _ => Out) ∅ j chals t A y l).via fun
      | .inl c => low G H a b g₀ (.inl c) | .inr z => pure (g' z) := by
  set f : (c : (L.Call ⊕ Bytes) ⊕ Wire.Table F.R) → V.Game (Two (Two L.Ans fun _ => Out) Table.Val c) := fun
    | .inl c => low G H a b g₀ (.inl c) | .inr z => pure (g' z) with hf
  have one (z) : (look (A := Two L.Ans fun _ => Out) z).via f = pure (g' z) := via_call ..
  have same (z) : (look (A := Two L.Ans fun _ => Out) (.hash z)).via (low G H a b g₀) = (look (A := Two L.Ans fun _ => Out) (.hash z)).via f := by
    rw [low_hash, one, hh]
  have e₁ : (m.bare (Y := Two L.Ans fun _ => Out) ∅ j chals t l).via (low G H a b g₀) = (m.bare ∅ j chals t l).via f := by
    cases l <;> simp only [Mine.bare, Mine.garble, all, via_ite, via_map, via_bind, via_each, via_pure, same]
  have e₂ : (m.streams (Y := Two L.Ans fun _ => Out) j t l).via (low G H a b g₀) = (m.streams j t l).via f := by
    cases l <;> simp only [Mine.streams, all, via_ite, via_map, via_bind, via_each, via_pure, same]
  rw [Layers.send, Mine.send, via_bind, low_pads, pure_bind, via_bind, e₁, via_bind, one, pure_bind, via_bind]
  refine congrArg _ (funext fun x => ?_)
  rw [via_bind, e₂, via_bind]
  refine congrArg _ (funext fun x' => ?_)
  rw [via_pure, via_pure, hp]
  congr 4
  funext O
  rw [sdiff_empty]
  exact congrArg _ (sum_congr rfl fun i hi => by simp only [if_neg (ne_of_mem_erase hi)])
theorem send_side (m : Mine F.R) {Q : Type} {Z : Q → Type} {j} {t t' : Aside F.R} (own : (t j).2 = (t' j).2) (out : ∀ l, l ≠ j → (t j).1 l = (t' j).1 l) (A y x) :
    m.send (Y := Z) ∅ j [] t A y (.commit x) = m.send ∅ j [] t' A y (.commit x) := by
  have r (l c) : m.rho ∅ t x j l c = m.rho ∅ t' x j l c := by
    simp only [Mine.rho, notMem_empty, or_self, if_false]
    split_ifs with e
    · rfl
    · rw [out l (Ne.symm e)]
  simp only [Mine.send, Mine.bare, Mine.garble, Mine.streams, r]
  rw [own]
variable (G H b) in
/-- The answers to the book. -/
def told : (z : Bytes ⊕ Two.Ask p) → Two (fun _ => Out) Two.Ask.Reply z
  | .inl z => H z | .inr (.plus κ l i) => shiftOf G b (κ, l, i) | .inr z => blank z
theorem law_shifted (c : Two.Code p α) : lawWith h (plain G H a b g₀ (G.shifted c)) u = (fixed (told G H b) c).map (·, u) := by
  rw [Digests.shifted, plain, via_via]
  refine Specified.Witness.still_via h (o := fun _ => false) (fun z _ => ?_) (.none c 0)
  rcases z with z | z
  · rfl
  · cases z <;> first | rfl | exact congrArg (lawWith h · u) (plain_upon ..)

/-! ## Moves -/
theorem law_move (x hx s) : lawWith (step G H a b g₀ h N key) (move G x hx) (s, u) =
    (lawWith h (plain G H a b g₀ (G.turn N key x s)) u).map fun r => (r.1.1, r.1.2, r.2) := lawWith_call ..
theorem law_raw {s : F.Home} (hk : s.desk.book.key ≠ none) (z) : lawWith (step G H a b g₀ h N key) (raw G z) ((s, k), u) = .pure (b z, (s, k), u) := by
  refine (lawWith_call ..).trans ?_
  rcases z with ⟨t | _ | _ | _ | _, ds⟩
  case inr.shift => simp only [step, Common.under, answer, if_neg hk]; exact PMF.pure_map ..
  all_goals exact PMF.pure_map ..
theorem law_upon {s : F.Home} (hk : s.desk.book.key ≠ none) (v f) :
    lawWith (step G H a b g₀ h N key) (upon G v f) ((s, k), u) = .pure (valueOn G b v f, (s, k), u) := by
  refine (lawWith_seq ..).trans ?_
  rw [law_digests (nd := fun t ds => b (.inl t, ds)) fun t ds => law_raw hk _, PMF.pure_bind]
  exact law_raw hk _
/-- A list is filed under its coin. -/
def Filed (B : Book p) : Prop := ∀ j m o, B.lists j m = some o → m = o.view.list.coin
theorem Filed.put {B B' : Book p} (f : Filed B) (j m) {v : Option (Open p)} (e : B'.lists = update B.lists j (update (B.lists j) m v))
    (hv : ∀ o, v = some o → m = o.view.list.coin) : Filed B' := fun i m' o x => by
  rw [e] at x
  by_cases c : i = j
  · subst c
    rw [update_self] at x
    by_cases d : m' = m
    · subst d; exact hv o (by simpa using x)
    · exact f i m' o (by simpa [d] using x)
  · exact f i m' o (by simpa [c] using x)
theorem act_filed {B : Book p} (f : Filed B) (D : Finset p.Party) (q : Public) {x : Two.Call p} {cm} (hx : Later cm x) :
    Leaves (fun r => Filed r.2) (B.act ∅ D N q x) := by
  have lv (j m keep) : Filed (B.leave j m keep) := f.put j m (v := none) rfl nofun
  have ite' {P : x.Reply × Book p → Prop} {a b : Two.Code p (x.Reply × Book p)} {c : Prop} [Decidable c] (ha : Leaves P a) (hb : Leaves P b) :
      Leaves P (if c then a else b) := by split; exacts [ha, hb]
  cases x <;> first | exact hx.elim | simp only [Book.act]
  · exact fun _ => f
  · show Filed (ite _ _ _)
    split_ifs <;> exact f
  · next j l =>
    refine ite' ?_ f
    generalize hB : Book.send _ j l.coin _ = B'
    have n : Filed B' := hB ▸ f.put j l.coin rfl fun o e => by cases e; rfl
    exact ite' (fun _ => n) n
  · next j m toss more =>
    cases e : B.lists j m with
    | none => exact f
    | some o =>
      refine ite' ((MoulinTables.Honest.leaves_bind _ _).2 (MoulinTables.Honest.leaves_all _ fun picks => ite' (lv j m _) ?_)) f
      have n := f.put (B' := B.send j m ⟨⟨o.view.list, if o.view.steps = [] then toss else o.view.toss, o.view.steps ++ [more]⟩, o.sent + more⟩) j m rfl
        fun o' x => by cases x; exact f j m o e
      generalize Book.send _ _ _ _ = B' at n ⊢
      show Filed _
      dsimp only
      cases B'.records m with
      | none => exact n
      | some r => simp only [Option.elim_some]; split_ifs <;> exact n
  · show Filed _
    dsimp only
    split
    · split_ifs
      exacts [lv _ _ _, f]
    · exact f
  · exact lv _ _ _
  · show Filed _
    dsimp only
    split
    exacts [lv _ _ _, f, f]
  · next j =>
    intro i m o x
    by_cases c : i = j
    · subst c; simp at x
    · exact f i m o (by simpa [c] using x)
variable (C' g key W n Y) in
/-- What the moves keep. -/
def Kept (sh : p.Party → Shares) (s : F.Home) : Prop := Level C' g key W n Y False s ∧ (∀ j, (s.mine j).shares j n = sh j) ∧ Filed s.desk.book
variable (C' g key W n Y k u) in
/-- The two sides of a move. -/
def Alike (sh : p.Party → Shares) {ρ : Type} (l : PMF (ρ × (F.Home × L.Rings) × σ)) (l' : PMF (ρ × Desk F.R)) : Prop :=
  ∃ μ : PMF (ρ × F.Home), l = μ.map (fun r => (r.1, (r.2, k), u)) ∧ l' = μ.map (fun r => (r.1, r.2.desk)) ∧ ∀ r ∈ μ.support, Kept C' g key W n Y sh r.2
variable {sh : p.Party → Shares}
theorem Alike.pure {ρ : Type} {r : ρ} {f : F.Home} {l l'} (i : Kept C' g key W n Y sh f) (e : l = .pure (r, (f, k), u)) (e' : l' = .pure (r, f.desk)) :
    Alike C' g key k u W n Y sh l l' :=
  ⟨.pure (r, f), by rw [e, PMF.pure_map], by rw [e', PMF.pure_map], fun _ hr => by rw [(PMF.mem_support_pure_iff ..).1 hr]; exact i⟩

variable (full : Full k κ) (near : Near C'.1 g' g Y n) (hh : ∀ z, g' (.hash z) = hashOf G b g₀ z) (hp : ∀ l, g' (.pads l) = padsOf G a b κ l)
  {s : F.Home} (i : Kept C' g key W n Y sh s) {y : p.Party → Pair}
include full near hh hp i
theorem commit_move (side : ∀ j, asideAt g' n j = (fun l c => a (.part (κ s(j, l)) n j l c), L.draws (first j))) (seed : ∀ x j, a (.seed x j n) = first j)
    (hy : ∀ j, y j = L.noise (a (.stream (L.short (first j)))) (sh j)) (j x) :
    Alike C' g key k u W n Y sh (lawWith (step G H a b g₀ h N key) (move G (.commit j x)) ((s, k), u))
      (wireAt H g key C'.1 N W y (shiftOf G b) (.inr (.commit j x)) s.desk) := by
  erw [law_move]
  rw [Digests.turn, plain_route, Layers.turn, wireAt]
  swap
  · nofun
  by_cases c : s.desk.Waits j x ∧ (x ∈ s.desk.book.committed ∨ s.desk.book.tries < N)
  swap
  · rw [if_neg c, if_neg c]
    exact .pure i (PMF.pure_map ..) rfl
  obtain ⟨hj, rfl, -⟩ := (i.1.book.at' c.1.1).attempt
  let D := s.desk.book
  let D' : Book p := if x ∈ D.committed then D else { D with committed := insert x D.committed, tries := D.tries + 1 }
  have hm := (i.1.holds j hj).1
  let m := s.mine j
  let f : F.Home := { s with
    desk := { s.desk with book := D', committed := insert (j, x) s.desk.committed }
    mine := update s.mine j { m with keys := update m.keys x (m.bunch ∅ j (asideAt g x) x) } }
  let out : Option (Message F.R) := some ⟨.commit x, sentAt g ∅ C'.1 ⟨Mirror.bare key.1.2 [], values key W, 0, fun _ => y j⟩ j (.commit x)⟩
  have lv : Kept C' g key W x Y sh f := by
    have nb := i.1.book.grow (Set.subset_insert (j, x) _)
    refine ⟨⟨by simp only [f, D']; split_ifs; exacts [nb, ⟨nb.key, nb.made, nb.marks, nb.lists⟩], i.1.named, fun l hl => ?_, fun l hl b => ?_⟩, fun l => ?_, by
      simp only [f, D']; split_ifs <;> exact i.2.2⟩ <;>
      by_cases e : l = j <;> simp only [f]
    · subst e; rw [update_self]; exact ⟨⟨hm.slot, hm.key', hm.mask, hm.test, hm.bit, hm.seeds, hm.coin⟩, False.elim⟩
    · rw [update_of_ne e]; exact i.1.holds l hl
    · subst e; rw [update_self]; dsimp only; rw [update_self]; exact bunch_eq hm b
    · rw [update_of_ne e]; exact i.1.keys l (hl.resolve_left fun x => e (congrArg Prod.fst x)) b
    · subst e; rw [update_self]; exact i.2.1 l
    · rw [update_of_ne e]; exact i.2.1 l
  rw [if_pos c, if_pos c]
  refine .pure (r := out) lv ?_ ?_
  · have ask (z : L.Ask) (hz : ∀ e l w, z ≠ .pad e l w) : (L.ask z).via (low G H a b g₀) = pure (a z) := by
      cases z <;> first | rfl | exact (hz _ _ _ rfl).elim
    have at' : k.at j = ring κ j := by rw [Layers.Rings.at, full j hj]; rfl
    have sd (l) : asideAt g x l = (fun l' c => a (.part (κ s(l, l')) x l l' c), L.draws (first l)) := by rw [← near.side, side]
    have bu : m.bunch ∅ j (fun o => ((fun x' l c => if x' = j then (if l = j then 0 else a (.part (κ s(j, l)) x j l c))
        else if l = j then a (.part (κ s(j, x')) x x' j c) else (0 : F.R.K)) o, L.draws (first j))) x = m.bunch ∅ j (asideAt g x) x := by
      funext c l
      simp only [Mine.bunch, Mine.rho, notMem_empty, or_self, if_false, sd, if_true]
      split_ifs
      · rfl
      · rw [Sym2.eq_swap]
      · rfl
    rw [via_bind, via_sample, lawWith_sample_seq, PMF.map_bind]
    refine (congrArg _ (funext fun z => ?_)).trans (PMF.bind_const ..)
    rw [via_bind, ask _ (fun _ _ _ e => by cases e), pure_bind, seed, via_bind, ask _ (fun _ _ _ e => by cases e), pure_bind, via_bind, at', low_parts, pure_bind, via_bind, low_send hh hp, i.2.1, ← hy,
      send_side (t' := asideAt g x) _ (by rw [sd]) fun l e => by rw [sd]; funext c; simp only [if_true, if_neg e],
      via_send hm key.1.2 [] near (fun _ => rfl) (y j) (l := .commit x) ⟨rfl, rfl⟩ 0, pure_bind, via_pure, lawWith_pure, PMF.pure_map]
    rw [bu]
  · rw [i.1.setting]
    erw [fixed_send g ∅ C'.1 ⟨Mirror.bare key.1.2 [], values key W, 0, fun _ => y j⟩ H j (.commit x)]
    exact PMF.pure_map ..
omit full near hh hp in
theorem show_move (only : ∀ j ρ, let own := Named.bunch ∅ C'.1 {} (Clerk.hiddenAt g n) n j true
      b (.inl (.key n j true ρ), []) = b (.inl (.key n j true own), []) → ρ = own) (j m l ρ) :
    Alike C' g key k u W n Y sh (lawWith (step G H a b g₀ h N key) (toTop G (.inr (.show j m l ρ))) ((s, k), u))
      (wireAt H g key C'.1 N W y (shiftOf G b) (.inr (.show j m l ρ)) s.desk) := by
  have e := wire_show H g key ∅ C'.1 N j m l ρ s.desk W
  rw [Clerk.play, lawWith_call] at e
  have hk : s.desk.book.key ≠ none := by rw [i.1.book.key]; nofun
  rw [show wireAt H g key C'.1 N W y (shiftOf G b) (.inr (.show j m l ρ)) s.desk = (wire H g key ∅ C'.1 N (.inr (.show j m l ρ)) (s.desk, W)).map
    fun r => (r.1, r.2.1) from rfl, e, toTop, lawWith_seq, law_raw hk, PMF.pure_bind, lawWith_call]
  simp only [step, Common.under, answer, Digests.shows]
  cases x : s.desk.sentAt j m l with
  | none => exact .pure i (PMF.pure_map ..) (PMF.pure_map ..)
  | some z =>
    obtain ⟨o, ho, ek⟩ := Option.bind_eq_some_iff.1 x
    have w := i.1.book.lists j m o ho
    obtain rfl : z = n := by split_ifs at ek with c; exact (Option.some.inj ek).symm.trans (at_list w c)
    obtain rfl : m = z := (i.2.2 j m o ho).trans w.2.2.1
    have d := plain_digests (H := H) (a := a) (b := b) (g₀ := g₀) (Forest.one (.key m j true ((s.mine j).keys m true)))
    rw [plain] at d
    rw [Option.elim_some, Option.elim_some, i.1.named, plain, via_map, via_bind, d, pure_bind, i.1.keys j w.2.1]
    by_cases c : ρ = Named.bunch ∅ C'.1 {} (Clerk.hiddenAt g m) m j true
    · have st : Book.step ∅ univ N (.reclaim j m l) s.desk.book = pure ((), still ∅ univ N s.desk.book (.reclaim j m l)) := by
        simp only [still, Book.step, i.1.book.key, Book.act]; rfl
      have ok := (act_keeps i.1.book ∅ univ N (x := .reclaim j m l) trivial).2
      have fl := act_filed (N := N) i.2.2 univ key.pub (x := .reclaim j m l) (cm := ∅) trivial
      rw [← step_eq i.1.book.key, st] at ok fl
      rw [if_pos c, if_pos (by rw [c]; rfl), st, lawWith_pure, PMF.pure_map]
      exact .pure (f := { s with desk := { s.desk with book := still ∅ univ N s.desk.book (.reclaim j m l) } }) ⟨⟨ok.1, i.1.named, i.1.holds, i.1.keys⟩, i.2.1, fl⟩
        (PMF.pure_map ..) (PMF.pure_map ..)
    · have no : ¬ Forest.eval (fun t ds => b (.inl t, ds)) (Forest.one (.key m j true (Named.bunch ∅ C'.1 {} (Clerk.hiddenAt g m) m j true))) =
          [b (.inl (.key m j true ρ), [])] := fun z => c (only j ρ (List.cons.inj z).1.symm)
      rw [if_neg c, if_neg no]
      exact .pure i (PMF.pure_map ..) (PMF.pure_map ..)
theorem late_move {x : Two.Call p} (late : Frame.Late x) (hx) (named) :
    Alike C' g key k u W n Y sh (lawWith (step G H a b g₀ h N key) (move G (.late x) hx) ((s, k), u))
      (wireAt H g key C'.1 N W y (shiftOf G b) (.inr (.call x named)) s.desk) := by
  rw [law_move, Digests.turn, wireAt]
  by_cases ad : s.desk.Admits x
  swap
  · rw [if_neg ad, if_neg fun c => ad c.2]
    exact .pure i (PMF.pure_map ..) rfl
  have kp := act_keeps i.1.book ∅ C'.1 N (x := x) (by cases x <;> first | exact late.elim | exact ad | trivial)
  have fl := act_filed (N := N) i.2.2 C'.1 key.pub (x := x) (cm := s.desk.committed) (by cases x <;> first | exact late.elim | exact ad | trivial)
  rw [← step_eq i.1.book.key] at kp fl
  have facts (o) (ho : o ∈ (fixed (told G H b) (Book.step ∅ C'.1 N x s.desk.book)).support) :
      Narrowed n s.desk.committed key.pub o.2 ∧ (s.desk.note (fun _ => {}) o.2 x o.1).1 = { s.desk with book := o.2 } ∧
      ∀ m ∈ (s.desk.note (fun _ => {}) o.2 x o.1).2, m.1 ∈ p.preparers ∧ Mirror.Reads C'.1 g n m.1 (s.mine m.1) 0 m.2 := by
    obtain ⟨nb, tk⟩ := fixed_keeps _ kp.2 o ho
    obtain ⟨r, D⟩ := o
    refine ⟨nb, ?_⟩
    dsimp only at nb tk ⊢
    cases x
    case list => cases r; exacts [⟨rfl, fun _ hm => nomatch hm⟩, ⟨rfl, fun m hm => by cases hm; exact tk⟩]
    case step => cases r; exacts [⟨rfl, fun _ hm => nomatch hm⟩, ⟨rfl, fun m hm => by
      obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 hm
      have z := nb.lists _ _ o ho
      exact ⟨z.1, z.2.2.1, z.2.2.2.2.1 ▸ z.2.2.2.2.2.1.trans z.2.2.2.2.2.2, fun n hn => at_list z (z.2.2.2.2.1 ▸ hn), i.1.keys _ z.2.1⟩⟩]
    all_goals first | exact late.elim | exact ⟨rfl, fun _ hm => nomatch hm⟩
  let home (D : Book p) : F.Home := { s with desk := { s.desk with book := D } }
  have lv (o) (ho : o ∈ (fixed (told G H b) (Book.step ∅ C'.1 N x s.desk.book)).support) : Kept C' g key W n Y sh (home o.2) :=
    ⟨⟨(facts o ho).1, i.1.named, i.1.holds, i.1.keys⟩, i.2.1, fixed_keeps _ fl o ho⟩
  refine ⟨(fixed (told G H b) (Book.step ∅ C'.1 N x s.desk.book)).bind fun o =>
      (s.desk.note (fun _ => {}) o.2 x o.1).2.elim (.pure ((o.1, none), home o.2)) fun m => (fixed (told G H b) ((home o.2).desk.picks m.2)).map fun c =>
        ((o.1, some ⟨m.2, sentAt g ∅ C'.1 ⟨Mirror.bare key.1.2 c, values key W, 0, fun _ => 0⟩ m.1 m.2⟩), home o.2), ?_, ?_, fun r hr => ?_⟩
  · have sf {β : Type} (c : Two.Code p β) := law_shifted (H := H) (a := a) (b := b) (g₀ := g₀) (h := h) (u := u) c
    simp only [plain] at sf
    rw [if_pos ⟨late, ad⟩, plain, via_bind, lawWith_seq, sf, PMF.bind_map, PMF.map_bind, PMF.map_bind]
    refine bind_congr_support _ fun o ho => ?_
    obtain ⟨-, n₁, nt⟩ := facts o ho
    obtain ⟨r, D⟩ := o
    simp only [comp_apply] at n₁ nt ⊢
    rcases e : s.desk.note (fun _ => {}) D x r with ⟨W', _ | ⟨j, l⟩⟩ <;> simp only [e] at n₁ nt ⊢ <;> subst n₁
    · rw [Option.elim_none, PMF.pure_map]; exact PMF.pure_map ..
    · obtain ⟨hj, z⟩ := nt _ rfl
      have at' : k.at j = ring κ j := by rw [Layers.Rings.at, full j hj]; rfl
      rw [via_bind, lawWith_seq, sf, PMF.bind_map, PMF.map_bind, Option.elim_some, PMF.map_comp, ← PMF.bind_pure_comp]
      refine congrArg _ (funext fun c => ?_)
      simp only [comp_apply]
      have rt := plain_route (H := H) (a := a) (b := b) (g₀ := g₀) (L.send (s.mine j) (k.at j) j c 0 key.1.2 0 l)
      rw [plain] at rt
      rw [via_map, rt, at', low_send hh hp, via_send (i.1.holds j hj).1 key.1.2 c near (fun _ => rfl) 0 z 0]
      exact PMF.pure_map ..
  · rw [if_pos ad, PMF.map_bind]
    refine bind_congr_support _ fun o ho => ?_
    obtain ⟨nb, n₁, -⟩ := facts o ho
    have st (c) := (lv o ho).1.setting c
    obtain ⟨r, D⟩ := o
    simp only at n₁ nb st ⊢
    rcases e : s.desk.note (fun _ => {}) D x r with ⟨W', _ | ⟨j, l⟩⟩ <;> simp only [e] at n₁ ⊢ <;> subst n₁
    · rw [Option.elim_none, PMF.pure_map]
    · rw [Option.elim_some, PMF.map_comp, ← PMF.bind_pure_comp]
      refine congrArg _ (funext fun c => ?_)
      erw [st c, fixed_send g ∅ C'.1 ⟨Mirror.bare key.1.2 c, values key W, 0, fun _ => 0⟩ H j l]
      exact PMF.pure_map ..
  · obtain ⟨o, ho, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    cases e : (s.desk.note (fun _ => {}) o.2 x o.1).2 <;> rw [e] at hr
    · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact lv o ho
    · obtain ⟨c, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact lv o ho
/-- One move. -/
theorem one_move (side : ∀ j, asideAt g' n j = (fun l c => a (.part (κ s(j, l)) n j l c), L.draws (first j))) (seed : ∀ x j, a (.seed x j n) = first j)
    (hy : ∀ j, y j = L.noise (a (.stream (L.short (first j)))) (sh j)) (only : ∀ j ρ, let own := Named.bunch ∅ C'.1 {} (Clerk.hiddenAt g n) n j true
      b (.inl (.key n j true ρ), []) = b (.inl (.key n j true own), []) → ρ = own) {x : Bytes ⊕ Move F.R} (hx : After x) :
    Alike C' g key k u W n Y sh (lawWith (step G H a b g₀ h N key) ((lateOn _ _ x).via (toTop G)) ((s, k), u))
      (wireAt H g key C'.1 N W y (shiftOf G b) x s.desk) := by
  have hk : s.desk.book.key ≠ none := by rw [i.1.book.key]; nofun
  rcases x with z | z | ⟨j, m⟩ | ⟨j, m, l, ρ⟩ | ⟨x, named⟩ <;> rw [lateOn, askOn, via_call]
  · exact .pure (r := H z) i ((lawWith_call ..).trans (PMF.pure_map ..)) (PMF.pure_map ..)
  · refine .pure (r := g (.hash z)) i ?_ (PMF.pure_map ..)
    rw [← near.hash, hh]
    cases z <;> first | exact law_upon hk .. | exact (lawWith_call ..).trans (PMF.pure_map ..)
  · exact commit_move full near hh hp i side seed hy j m
  · exact show_move i only j m l ρ
  · have late : Frame.Late x := hx
    cases x <;> first | exact late.elim | skip
    case plus e l m =>
      refine .pure (r := (shiftOf G b (e, l, m), none)) i ((lawWith_map ..).trans ((congrArg _ (law_upon hk ..)).trans (PMF.pure_map ..))) ?_
      rw [wireAt, if_pos (show s.desk.Admits (.plus e l m) from trivial), step_eq i.1.book.key]
      exact PMF.pure_bind ..
    all_goals
      have e := late_move (N := N) (H := H) (h := h) (u := u) (y := y) full near hh hp i late ⟨trivial, trivial⟩ named
      refine Eq.subst (motive := fun q => Alike C' g key k u W n Y sh (lawWith (step G H a b g₀ h N key) q ((s, k), u)) _) (Eq.symm ?_) e
      exact dif_pos _
end Lower
open Lower

theorem down : Down := by
  intro p F C' V L G N ε H a b g₀ g g' σ α h key s k u κ W n Y first P _ _ hs full hm near hh hp side seed only hP
  generalize hy : (fun j => L.noise (a (.stream (L.short (first j)))) ((s.mine j).shares j n)) = y
  generalize hsh : (fun j => (s.mine j).shares j n) = sh
  replace hy (j) : y j = L.noise (a (.stream (L.short (first j)))) (sh j) := by rw [← hy, ← hsh]
  have i : Kept C' g key W n Y sh s := ⟨⟨hs ▸ filled_narrowed, fun y => by rw [hs]; rfl, fun j hj => ⟨hm j hj, False.elim⟩,
    fun j hj => by rw [hs] at hj; exact hj.elim⟩, congrFun hsh, by rw [hs]; exact nofun⟩
  clear hs hm hsh
  rw [via_via]
  induction P generalizing s with
  | ret x => exact (PMF.pure_map ..).trans (PMF.pure_map (fun r : α × Wire.Desk F.R => (r.1, r.2, u)) (x, s.desk)).symm
  | draw l f ih => exact (PMF.map_bind ..).trans ((Common.bind_congr_support l fun c hc => ih c s (hP c hc) i).trans (PMF.map_bind ..).symm)
  | ask x f ih =>
    obtain ⟨μ, e, e', lv⟩ := one_move (N := N) (H := H) (h := h) (u := u) full near hh hp i side seed hy only hP.1
    erw [Common.lawWith_seq]
    show _ = ((wireAt H g key C'.1 N W y (shiftOf G b) x _).bind _).map _
    rw [e, e', PMF.bind_map, PMF.bind_map, PMF.map_bind, PMF.map_bind]
    exact Common.bind_congr_support _ fun r hr => ih _ r.2 (hP.2 _) (lv r hr)

end MoulinTables.Two.Run.Top
