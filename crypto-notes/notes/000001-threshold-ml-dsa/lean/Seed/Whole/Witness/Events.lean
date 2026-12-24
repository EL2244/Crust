import Seed.Whole.Witness.WeakKem
/-! # Two events of the game can be reached: a false field and bent points -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Whole
open Classical Finset Common Seed.Uq Seed.Session Seed.Session.Real Seed.Witness.Session
open Seed.Session.Frame (Safe Book hshare hparts hstream hdealing truePairs)
section General
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Sd Cn EK DK Ct VK : Type} {k : ℕ} {Y α : Type}
  [Fintype VK] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} {Dg Ss SK O Rn Sg : Type}
  [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G]
  [Nonempty G] [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd] [Nonempty Sd]
  [Fintype Cn] [Nonempty Cn] [Fintype Ss] [Nonempty Ss] {N B : ℕ} {ε η : ℝ}
  {sig : Option (Pr ⊕ P) → Sig Ss VK SK (Msg w Dg O) Rn Sg} {sd : Pr ⊕ P → Ss}
  {w' : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} {real : Bool} {z : Draws w Dg Y}

/-! ## A false field -/
variable (w) in
/-- A table whose entry on row v fits the pad y and adds e to it. -/
def fitting (s : S) (δ : Dg) (v : V) (j : F) (y : p.Pair v) (e : p.Pad v) : Tab w Dg where
  s := s
  run := δ
  dealers := {j}
  listed := ∅
  coin := 0
  capsule _ _ := none
  entry := Function.update 0 v fun _ _ => (e, tag 0 y)
variable (w Dg Y Ss O) (proc : F → Pr) (s₀ : Sg) (c₀ : Rn) (s : S) (j : F) (v : V) (ct : Ct) (e : p.Pad v) in
/-- After an honest session j votes, and two tables that fit its key and differ by e are handed in. -/
def shifter : SAdversary w Dg Y Ss O Rn Sg Unit :=
  honest proc s₀ c₀ (p.committee s) j fun b =>
    let r : w.τ.Run := (s, joinsIn (τ := τ w Dg) s b.1)
    .ask (.kem (.game (.hash (.run r)))) fun o : Option Dg => let δ := o.getD (choice ‹_›)
      .ask (.kem (.game (.vote r v j 0 ct))) fun κ : Option (Option K) =>
        .ask (.kem (.game (.hashPad δ v j 0 (κ.join.getD (choice ‹_›))))) fun y : Option (p.Pair v) =>
          .ask (.fix (fitting w s δ v j (y.getD 0) 0) fun _ => s₀) fun _ =>
            .ask (.fix (fitting w s δ v j (y.getD 0) e) fun _ => s₀) fun _ => .ret ()
variable {proc : F → Pr} {s₀ : Sg} {c₀ : Rn} {s : S} {j : F}
theorem shifter_runs (hw : w'.Ok N B ε η) (hf : AllFind w') (h : Team w' proc (p.committee s) s) (c : Code w' Dg)
    (all : ∀ b v m g, (sig b).verify v m g) (one : ∀ π, proc (w.point π) = π) (att : ∀ π, w.attempt π = s)
    (ha : w'.attempt = w.attempt) (hp : w'.point = w.point) (hj : j ∈ p.committee s) {v : V} (ct : Ct) {e : p.Pad v}
    (he : e ≠ 0) : ∃ o, Runs (sHost sig sd w' real z) (shifter Y w Dg Ss O proc s₀ c₀ s j v ct e) [] o ∧
      let σ := Witness.Session.sAfter sig sd w' z o.2
      FalseField (z.to w') σ ∧ σ.book.corrupt = ∅ ∧ ∀ t ∈ σ.fixed, ∃ r D, Of (z.to w') σ r D t.1 := by
  obtain ⟨xs, xJ, eJ, b2, f2, d2, val, lift⟩ := honest_runs sd real z s₀ c₀ j hw hf h c (fun _ _ _ _ => all ..) one att ha hp
  obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 d2
  set r := runOf' w' proc (p.committee s) s
  set δ := z.hash (.run r)
  set κ := z.key δ v j 0 (w'.lasting (p.party s j))
  set y := z.pad δ v j 0 κ
  set x3 : List (SCall w Dg O Rn Sg) := .kem (.game (.hashPad δ v j 0 κ)) :: .kem (.game (.vote r v j 0 ct)) ::
    .kem (.game (.hash (.run r))) :: xs
  set σ := Witness.Session.sAfter sig sd w' z x3
  have bv : (Witness.Session.sAfter sig sd w' z xs).book.step Safe (.vote r v j 0 ct) = { votes := {(r, v, j)} } := by
    rw [b2]; exact (Witness.Session.step_free rfl rfl).trans rfl
  have e3 : σ = step (z.to w') (step (z.to w') (step (z.to w') (Witness.Session.sAfter sig sd w' z xs) Safe
      (.hash (.run r))) Safe (.vote r v j 0 ct)) Safe (.hashPad δ v j 0 κ) := by
    simp only [σ, x3]
    rw [kem_after id, kem_after id, kem_after id]; rfl
  have g1 : σ.book = { votes := {(r, v, j)} } := by rw [e3]; exact bv
  have g2 : σ.record = (Witness.Session.sAfter sig sd w' z xs).record ∧ σ.fixed = [] := by rw [e3]; exact ⟨rfl, f2⟩
  have ce : ∀ e, Certified sig (keysOf sig sd) (fitting w s δ v j y e) (z.hash (.root (fitting w s δ v j y e)))
      fun _ => s₀ := fun _ => h.many.trans (card_le_card fun i hi => mem_filter.2 ⟨hi, all ..⟩)
  have g3 : Witness.Session.sAfter sig sd w' z (.fix (fitting w s δ v j y e) (fun _ => s₀) ::
      .fix (fitting w s δ v j y 0) (fun _ => s₀) :: x3) =
      { σ with fixed := [(fitting w s δ v j y e, true), (fitting w s δ v j y 0, true)] } := by
    change sStep sig (keysOf sig sd) w' z (sStep sig (keysOf sig sd) w' z σ (.fix _ _)) (.fix _ _) = _
    simp only [sStep, if_pos (ce _), g1, g2.2]
    simp
  refine ⟨((), .fix (fitting w s δ v j y e) (fun _ => s₀) :: .fix (fitting w s δ v j y 0) (fun _ => s₀) :: x3),
    lift _ _ ?_, ?_⟩
  · dsimp only
    rw [eJ]
    refine Runs.ask ?_
    rw [kem_host id]
    refine Runs.ask ?_
    rw [kem_host id, show answerAt w' real z _ (.game (.vote r v j 0 ct)) = some κ from ?_]
    · refine Runs.ask ?_
      rw [kem_host id]
      exact Runs.ask (Runs.ask (Runs.ret ..))
    refine (if_pos ?_).trans (congrArg (fun a => some (z.key δ v j 0 a)) (if_pos rfl))
    rw [kem_after id]
    exact (congrArg Book.votes bv).ge (mem_singleton_self _)
  dsimp only
  rw [g3]
  refine ⟨?_, by rw [g1], fun t ht => ⟨r, D, ?_⟩⟩
  · by_contra n
    have key : ∀ a, (fitting w s δ v j y a, true) ∈ [(fitting w s δ v j y e, true), (fitting w s δ v j y 0, true)] →
        y.1 + a = value σ r D v j := fun a ha => by
      have k0 : derived (z.to w') δ s v j 0 none = κ := congrArg (z.key δ v j 0) (if_pos rfl)
      by_contra ne
      refine n ⟨_, ha, v, j, hj, {0}, ⟨by simp [Table.places, fitting], by simp [fitting], fun l hl => ?_⟩, ?_⟩
      · obtain rfl := mem_singleton.1 hl
        change tag 0 (z.pad δ v j 0 (derived (z.to w') δ s v j 0 none)) = _
        rw [k0]; simp [fitting, y]
      · rintro ⟨r', D', ⟨-, -, o3⟩, o4⟩
        replace o3 : (Witness.Session.sAfter sig sd w' z xs).record r' = some D' := g2.1 ▸ o3
        obtain rfl := (val _ _ o3).1
        obtain rfl : D = D' := Option.some.inj (hD.symm.trans o3)
        refine ne (Eq.trans ?_ o4)
        rw [Table.read, through_singleton]
        change _ = (z.pad δ v j 0 (derived (z.to w') δ s v j 0 none)).1 + _
        rw [k0]; simp [fitting, y]
    exact he (add_left_cancel ((key e (by simp)).trans (key 0 (by simp)).symm))
  · refine ⟨?_, ?_, (congrFun g2.1 r).trans hD⟩ <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl <;> rfl)

/-! ## Bent points -/
variable (w Dg) in
/-- What a dealer hands out: the signed dealing and the parts. -/
abbrev Handout := Dealing (F := F) (τ w Dg) × (F → Option (Part p (τ w Dg)))
/-- The inbox with the post of i alone. -/
def only (i : F) (d : Handout w Dg) (l : F) : Inbox p (τ w Dg) :=
  fun a => if a = i then some (.deal d.1, d.2 l, none) else none
variable (Y Ss O proc c₀) in
/-- Each listed member takes a round on it. -/
def hand (i : F) (d : Handout w Dg) (g : Sg) : List F → SAdversary w Dg Y Ss O Rn Sg Unit
  | [] => .ret ()
  | l :: L => .ask (.round (proc l) (only i d l) (fun _ => g) c₀) fun _ => hand i d g L
/-- The dealing in a post, with its parts. -/
def handout (y : Option (Post p (τ w Dg))) : Option (Handout w Dg) := match y with
  | some (_, .deal d, u, _) => some (d, u) | _ => none
variable (w Dg Y Ss O sig proc s₀ c₀ s) in
/-- All join and deal. The dealer i is corrupted, and its part for l₀ is moved by ζ and signed anew. -/
def bender (i l₀ : F) (ζ : p.Row) : SAdversary w Dg Y Ss O Rn Sg Unit :=
  behind proc s₀ c₀ (opening takes proc (p.committee s) i fun xJ aD => .ret (xJ, aD)) fun b =>
    match handout (b.2 i) with
    | none => .ret ()
    | some d =>
      let u : Option (Part p (τ w Dg)) := (d.2 l₀).map fun u => (u.1, u.2.map (· + (ζ, 0)))
      .ask (.kem (.game (.hash (.run (s, joinsIn (τ := τ w Dg) s b.1))))) fun δ : Option Dg =>
      .ask (.kem (.game (.hash (.part u)))) fun a : Option Dg =>
      .ask (.kem (.game (.corrupt (p.party s i)))) fun _ => .ask (.signSeed (.inl (proc i))) fun κ : Option Ss =>
        let d' : Handout w Dg := ((Function.update d.1.1 l₀ (a.getD (choice ‹_›)), d.1.2), Function.update d.2 l₀ u)
        hand Y Ss O proc c₀ i d' ((sig (some (.inl (proc i)))).sign ((sig (some (.inl (proc i)))).keygen
          (κ.getD (choice ‹_›))).2 (.inl (i, .run (δ.getD (choice ‹_›)), .inr (.deal d'.1))) c₀)
          ((p.committee s).erase i).toList
theorem hand_runs {i : F} {d : Handout w Dg} {g : Sg} {b : w'.Book} {m₀ : Member p (τ w' Dg)}
    {Q : F → Member p (τ w' Dg) → Prop} (hp : ∀ l ∈ p.committee s, w'.point (proc l) = l) :
    ∀ (L : List F) xs, L.Nodup → (∀ l ∈ L, l ∈ p.committee s) → (Witness.Session.sAfter sig sd w' z xs).book = b →
      (∀ l ∈ L, (Witness.Session.sAfter sig sd w' z xs).mem (proc l) = m₀) →
      (∀ l ∈ L, ∀ σ : State w' Dg, σ.book = b → σ.mem (proc l) = m₀ →
        ∃ m y, sOut sig (keysOf sig sd) w' z σ (proc l) (only i d l) (fun _ => g) = some (m, y) ∧ Q l m) →
      ∃ xs', Runs (sHost sig sd w' real z) (hand Y Ss O proc c₀ i d g L) xs ((), xs') ∧
        (Witness.Session.sAfter sig sd w' z xs').book = b ∧
        (∀ l ∈ L, Q l ((Witness.Session.sAfter sig sd w' z xs').mem (proc l))) ∧
        ∀ l ∈ p.committee s, l ∉ L → (Witness.Session.sAfter sig sd w' z xs').mem (proc l) =
          (Witness.Session.sAfter sig sd w' z xs).mem (proc l)
  | [], xs, _, _, hb, _, _ => ⟨xs, Runs.ret .., hb, nofun, fun _ _ _ => rfl⟩
  | l :: L, xs, hn, hL, hb, hm, hs => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 hn
    obtain ⟨m, y, e, q⟩ := hs l (by simp) _ hb (hm l (by simp))
    set x : SCall w Dg O Rn Sg := .round (proc l) (only i d l) (fun _ => g) c₀
    have e1 : (Witness.Session.sAfter sig sd w' z (x :: xs)).book = b ∧ (Witness.Session.sAfter sig sd w' z
        (x :: xs)).mem = Function.update (Witness.Session.sAfter sig sd w' z xs).mem (proc l) m := by
      rw [show Witness.Session.sAfter sig sd w' z (x :: xs) =
        sStep sig (keysOf sig sd) w' z (Witness.Session.sAfter sig sd w' z xs) x from rfl]
      simp only [x, sStep, e, hb, and_self]
    have ne : ∀ a ∈ p.committee s, a ≠ l → proc a ≠ proc l := fun a ha n c =>
      n ((hp a ha).symm.trans ((congrArg w'.point c).trans (hp l (hL l (by simp)))))
    obtain ⟨xs', r, b1, b2, b3⟩ := hand_runs hp L (x :: xs) n2 (fun a ha => hL a (by simp [ha])) e1.1
      (fun a ha => by
        rw [e1.2, Function.update_of_ne (ne a (hL a (by simp [ha])) fun c => n1 (c ▸ ha))]
        exact hm a (by simp [ha])) fun a ha => hs a (by simp [ha])
    refine ⟨xs', Runs.ask r, b1, fun a ha => ?_, fun a ha na => ?_⟩
    · rcases List.mem_cons.1 ha with rfl | ha
      · rw [b3 a (hL a (by simp)) n1, e1.2, Function.update_self]; exact q
      · exact b2 a ha
    · rw [b3 a ha fun c => na (by simp [c]), e1.2, Function.update_of_ne (ne a ha fun c => na (by simp [c]))]
variable (sig sd w' z) in
/-- The posts that a round reads. -/
def filt (σ : State w' Dg) (π : Pr) (x : Inbox p (τ w Dg)) (sg : F → Sg) : Inbox p (τ w Dg) := fun a =>
  (verified sig (keysOf sig sd) (viewOf w' z σ π) (w'.attempt π) x sg a).filter fun y =>
    Parses (w := w') (z.to w') (w'.attempt π) y.1
theorem sOut_eq {σ : State w' Dg} {π x sg} (h1 : p.party (w'.attempt π) (w'.point π) ∉ σ.book.corrupt)
    (h2 : π ∉ σ.book.wiped) (h3 : (σ.mem π).last ≠ some .join) : sOut sig (keysOf sig sd) w' z σ π x sg =
      Session.round (plan (w := w') (z.to w')) (env (w := w') (z.to w') π (σ.mem π).joins) (σ.mem π)
        (filt (w := w) sig sd w' z σ π x sg) := by
  simp only [sOut, if_neg h3]
  exact if_pos ⟨h1, .inl h2⟩
theorem filt_eq {σ : State w' Dg} {π x sg a y ek ρ} (h3 : (σ.mem π).last ≠ some .join)
    (hj : (σ.mem π).joins a = some (ek, .inl ρ)) (hx : x a = some y) (on : OneName (keysOf sig sd) y.1)
    (v : Verifies sig (keysOf sig sd) (.inl (.inl ρ)) (msg (keysOf sig sd) a (viewOf w' z σ π).2.1 y.1) (sg a))
    (pa : Parses (w := w') (z.to w') (w'.attempt π) y.1) : filt sig sd w' z σ π x sg a = some y := by
  have e : signer (viewOf w' z σ π) (w'.attempt π) a = some (.inl (.inl ρ)) := by
    simp only [signer, viewOf, decide_eq_true_eq, if_neg h3, hj]
    rfl
  simp only [filt, verified, hx, e]
  rw [Option.filter_some, if_pos (decide_eq_true ⟨on, _, rfl, v⟩), Option.filter_some, if_pos (decide_eq_true pa)]
/-- With a check that reads no value, a part that is moved by mv passes. -/
theorem receives (hw : w'.Ok N B ε η) (h : Team w' proc (p.committee s) s) (c : Code w' Dg)
    (blind : ∀ g, w'.base.check g = 0) {i l : F} (hi : i ∈ p.committee s) (a : l ∈ (p.committee s).erase i) :
    let r := runOf' w' proc (p.committee s) s; let z₀ := Dig.pull c (z.to w')
    ∀ (mv : p.Row) (d : Dealing (F := F) (τ w Dg)) u (x : Inbox p (τ w Dg)), (l ∈ w'.nodesOf r i → mv = 0) →
      d.2 = (hdealing z₀ r i).2 → u = (hparts z₀ r i l).map (fun u => (u.1, u.2.map (· + (mv, 0)))) →
      z.hash (.part u) = d.1 l → x i = some (.deal d, u, none) →
      receive (plan (w := w') (z.to w')) (env (w := w') (z.to w') (proc l) r.2) { last := some .deal, joins := r.2 }
        x i = some ((d, some ((hshare z₀ r i l).1 + mv)), some true) := by
  intro r z₀ mv d u x n0 hd hu dig hx
  set M := p.committee s
  set δ := z.hash (.run r)
  have lM := mem_of_mem_erase a
  obtain ⟨at', pt'⟩ := h.proc l lM
  have mem : w'.membersOf r = M := h.members
  have live : w'.Live r i := ⟨mem ▸ hi, mem ▸ h.many⟩
  set cap := w'.base.kem.encaps (w'.keys (proc l)).1 (w'.coins r i l false)
  have dealt : w'.dealt r i l = some cap := by
    rw [Frame.dealt, show r.2 l = some (w'.keys (proc l)) from if_pos lM]; rfl
  set q := plan (w := w') (z.to w')
  set e := env (w := w') (z.to w') (proc l) r.2
  set m₀ : Member p (τ w' Dg) := { last := some .deal, joins := r.2 }
  have ru : runOf q e m₀ = δ := by simp only [runOf, q, e, plan, env, at']; rfl
  have me : members e m₀ = M := by simp only [members, e, env, at']; exact mem
  have nd : nodes q e m₀ i = w'.nodesOf r i := by
    rw [nodes, me, Frame.nodesOf, mem]; exact congrArg (fun s => insert 0 (w'.base.streamed s M i)) at'
  let rs : Option (Point p w'.τ) :=
    if l ∈ w'.nodesOf r i then none else some (hshare z₀ r i l - hstream z₀ r i l + (mv, 0))
  have p1 : u = some (cap.1, rs) := by
    rw [hu, hparts, mem, if_pos a, dealt]
    simp only [rs, Option.map_some]
    split_ifs <;> rfl
  have p2 : q.kem.decaps (q.kem.keygen e.seed).2 cap.1 = cap.2 :=
    (hw.exact r i l).1 (proc l) at' pt' (if_pos lM) _ dealt
  have p3 : e.stream δ i l cap.2 + rs.getD 0 = hshare z₀ r i l + (mv, 0) := by
    rw [show e.stream δ i l cap.2 = hstream z₀ r i l by rw [hstream, dealt]; rfl]
    simp only [rs]
    split_ifs with n
    · rw [hshare, through_node n, if_neg fun e : l = 0 => hw.zero s (e ▸ lM), n0 n]
      rfl
    · simp only [Option.getD_some]; abel
  have p4 : through (w'.nodesOf r i) d.2 l = (hshare z₀ r i l).2 := by
    rw [through_congr (y := d.2) (y' := fun a => (hshare z₀ r i a).2) fun a ha => by
      simp only [hd, hdealing, if_pos ha, blind, LinearMap.zero_apply, add_zero]]
    exact through_poly ((Frame.poly_hshare (z := z₀) hw live).map (LinearMap.snd F _ _)) (Frame.card_nodes hw live).ge l
  have p5 : checked q e m₀ i l d cap.2 rs = some ((hshare z₀ r i l).1 + mv) := by
    simp only [checked, ru, nd, p3, p4]
    rw [if_pos ⟨by simp only [rs]; split_ifs with n <;> simp [n], by rw [show q.check _ = 0 from blind _]; simp⟩]
    rfl
  simp only [receive, hx, me, show e.me = l from pt', if_neg (not_not.2 hi), if_neg (ne_of_mem_erase a).symm, p1]
  rw [Option.filter_some, if_pos (decide_eq_true (p1 ▸ dig))]
  simp only [p2, p5, Option.isSome_some]
/-- The dealing of i with the part for l₀ moved by ζ. -/
def moved (c : Code w' Dg) (r : w'.τ.Run) (i l₀ : F) (ζ : p.Row) : Handout w Dg :=
  let z₀ := Dig.pull c (z.to w'); let d := dgD c (z.to w').hash r.1 (hdealing z₀ r i)
  let u : Option (Part p (τ w Dg)) := (hparts z₀ r i l₀).map fun u => (u.1, u.2.map (· + (ζ, 0)))
  ((Function.update d.1 l₀ (z.hash (.part u)), d.2), Function.update (hparts z₀ r i) l₀ u)
theorem moved_parses (c : Code w' Dg) {r : w'.τ.Run} {i l₀ : F} (hl : l₀ ∈ p.committee r.1) (ζ : p.Row) :
    Parses (w := w') (z.to w') r.1 (.deal (moved (z := z) c r i l₀ ζ).1) := fun a ha => by
  change Function.update _ l₀ _ a = _
  rw [Function.update_of_ne fun c : a = l₀ => ha (c ▸ hl)]
  exact if_neg ha
theorem receives_moved (hw : w'.Ok N B ε η) (h : Team w' proc (p.committee s) s) (c : Code w' Dg)
    (blind : ∀ g, w'.base.check g = 0) {i l l₀ : F} (hi : i ∈ p.committee s) (a : l ∈ (p.committee s).erase i)
    {ζ : p.Row} : let r := runOf' w' proc (p.committee s) s; let d := moved (z := z) c r i l₀ ζ
    (l₀ ∈ w'.nodesOf r i → ζ = 0) → ∀ x : Inbox p (τ w Dg), x i = some (.deal d.1, d.2 l, none) →
      receive (plan (w := w') (z.to w')) (env (w := w') (z.to w') (proc l) r.2) { last := some .deal, joins := r.2 }
        x i = some ((d.1, some ((hshare (Dig.pull c (z.to w')) r i l).1 + if l = l₀ then ζ else 0)), some true) := by
  intro r d n0 x hx
  refine receives hw h c blind hi a _ _ _ x (fun n => ?_) rfl ?_ ?_ hx
  · split_ifs with e
    · exact n0 (e ▸ n)
    · rfl
  · by_cases e : l = l₀
    · subst e; simp only [d, moved, Function.update_self, if_true]; rfl
    · simp only [d, moved, Function.update_of_ne e, if_neg e, Prod.mk_zero_zero, add_zero, Option.map_id']
      rfl
  · by_cases e : l = l₀
    · subst e; simp only [d, moved, Function.update_self]
    · simp only [d, moved, Function.update_of_ne e]
      change _ = dgHdr c _ s (hparts _ r i) l
      rw [dgHdr, if_pos (mem_of_mem_erase a), Dig.hparts_off (j := c.free s l) (c.free_out _ _ (mem_of_mem_erase a)).1]
      rfl
theorem bender_runs (hw : w'.Ok N B ε η) (h : Team w' proc (p.committee s) s) (c : Code w' Dg)
    (blind : ∀ g, w'.base.check g = 0) (hN : p.f s + 2 < #(p.committee s))
    (inj : Set.InjOn (p.party s) (p.committee s))
    (ok : ∀ b s m c, (sig b).verify ((sig b).keygen s).1 m ((sig b).sign ((sig b).keygen s).2 m c))
    (one : ∀ π, proc (w.point π) = π) (ha : w'.attempt = w.attempt) (hp : w'.point = w.point) {i l₀ : F}
    (hi : i ∈ p.committee s) (hl : l₀ ∈ (p.committee s).erase i) (hs : l₀ ∉ w'.base.streamed s (p.committee s) i)
    {ζ : p.Row} (hζ : ζ ≠ 0) : ∃ o, Runs (sHost sig sd w' real z) (bender Y w Dg Ss O sig proc s₀ c₀ s i l₀ ζ) [] o ∧
      Bent (Witness.Session.sAfter sig sd w' z o.2) ∧
        (Witness.Session.sAfter sig sd w' z o.2).book.corrupt = {p.party s i} := by
  obtain ⟨St, H, out, t0, e0, sv, lift⟩ := behind_runs (real := real) sd w' z proc s₀ c₀ ok one ha hp
    (Inbox p (τ w Dg) × (F → Option (Post p (τ w Dg))))
  obtain ⟨t1, xJ, n1, eJ, r1⟩ := opening_runs (j := i) hw sv h c (t0 := t0) (by rw [e0]; rfl)
  set M := p.committee s
  set r := runOf' w' proc M s
  set z₀ := Dig.pull c (z.to w')
  set δ := z.hash (.run r)
  have mem : w'.membersOf r = M := h.members
  have nz : ∀ l ∈ M, l ≠ 0 := fun l a e => hw.zero s (e ▸ a)
  have n0 : l₀ ∉ w'.nodesOf r i := fun a => (mem_insert.1 a).elim (nz _ (mem_of_mem_erase hl)) fun a => hs (mem ▸ a)
  set u : Option (Part p (τ w Dg)) := (hparts z₀ r i l₀).map fun u => (u.1, u.2.map (· + (ζ, 0)))
  set d := dgD c (z.to w').hash s (hdealing z₀ r i)
  set d' := moved (z := z) c r i l₀ ζ
  set x3 : List (SCall w Dg O Rn Sg) := .kem (.game (.corrupt (p.party s i))) :: .kem (.game (.hash (.part u))) ::
    .kem (.game (.hash (.run r))) :: out t1
  set b := ({} : w'.Book).move (.corrupt (p.party s i))
  have e3 : (Witness.Session.sAfter sig sd w' z x3).book = b ∧
      (Witness.Session.sAfter sig sd w' z x3).mem = (Witness.Session.sAfter sig sd w' z (out t1)).mem := by
    simp only [x3]
    rw [kem_after id, kem_after id, kem_after id]
    exact ⟨(congrArg (fun b : w'.Book => b.step Safe (.corrupt (p.party s i))) n1.book).trans
      (Witness.Session.step_free rfl rfl), rfl⟩
  set g := (sig (some (.inl (proc i)))).sign ((sig (some (.inl (proc i)))).keygen (sd (.inl (proc i)))).2
    (.inl (i, .run δ, .inr (.deal d'.1))) c₀
  let pt (l : F) : p.Row := (hshare z₀ r i l).1 + if l = l₀ then ζ else 0
  obtain ⟨xs, r2, b1, b2, -⟩ := hand_runs (real := real) (c₀ := c₀) (sig := sig) (sd := sd) (z := z) (i := i) (d := d')
    (g := g) (b := b) (m₀ := { last := some .deal, joins := r.2 })
    (Q := fun l m => m.joins = r.2 ∧ m.held i = some (d'.1, some (pt l))) (fun l a => (h.proc l a).2)
    (M.erase i).toList (.signSeed (.inl (proc i)) :: x3) (nodup_toList _) (fun l a => mem_of_mem_erase (mem_toList.1 a))
    e3.1 (fun l a => (congrFun e3.2 _).trans (n1.mem l (mem_of_mem_erase (mem_toList.1 a)))) fun l a σ hb hm => by
      have a := mem_toList.1 a
      have lM := mem_of_mem_erase a
      obtain ⟨at', pt'⟩ := h.proc l lM
      have nj : (σ.mem (proc l)).last ≠ some .join := by rw [hm]; nofun
      have hx : filt sig sd w' z σ (proc l) (only i d' l) (fun _ => g) i = some (.deal d'.1, d'.2 l, none) :=
        filt_eq nj (by rw [hm]; exact if_pos hi) (if_pos rfl) nofun (by
          rw [show (viewOf w' z σ (proc l)).2.1 = .run δ by
            simp only [viewOf, hm, context, runOf, plan, env, at']; rfl]
          exact ok ..) (by rw [at']; exact moved_parses (r := r) c (mem_of_mem_erase hl) ζ)
      have so := sOut_eq (w := w) (sig := sig) (sd := sd) (z := z) (x := only i d' l) (sg := fun _ => g) (by
        rw [hb, at', pt']
        exact fun c => ne_of_mem_erase a (inj lM hi (by simpa [b, Book.move] using c)))
        (by rw [hb]; exact notMem_empty _) nj
      rw [hm, round_state rfl] at so
      refine ⟨_, _, so, rfl, ?_⟩
      have rc := receives_moved hw h c blind hi a (fun n => absurd n n0) _ hx
      exact (congrArg (Option.map (·.1)) rc).trans rfl
  refine ⟨((), xs), lift _ _ t1 _ _ (r1 _ _ (Runs.ret ..)) ?_, ⟨r, i, d'.1, fun ⟨cf, hc⟩ => hζ ?_⟩,
    by rw [b1]; rfl⟩
  · dsimp only
    have ho : handout (w := w) (Dig.image (w := w') c (z.to w') s (deals (w := w') z₀ r M) i) =
        some (d, hparts (w := w') z₀ r i) := by
      simp only [Dig.image, deals, Witness.Session.each, if_pos hi]; rfl
    rw [ho, eJ]
    refine Runs.ask ?_
    rw [kem_host id]
    refine Runs.ask ?_
    rw [kem_host id]
    refine Runs.ask ?_
    rw [kem_host id]
    refine Runs.ask ?_
    rw [show (sHost sig sd w' real z (.signSeed (.inl (proc i))) x3) = (some (sd (.inl (proc i))), _ :: x3) from
      Prod.ext (if_pos ?_) rfl]
    · have ed : d' = ((Function.update d.1 l₀ (z.hash (.part u)), d.2), Function.update (hparts z₀ r i) l₀ u) := rfl
      simp only [g, ed] at r2
      exact r2
    change proc i ∈ (Witness.Session.sAfter sig sd w' z x3).book.exposed
    rw [e3.1]
    simp [b, Book.move, h.proc i hi]
  · have held : ∀ l ∈ M.erase i, pt l = at' (p.f s) cf l := fun l a => hc l _ (by
      obtain ⟨q1, q2⟩ := b2 l (mem_toList.2 a)
      have lM := mem_of_mem_erase a
      unfold heldAt
      rw [show r.2 l = some (w'.keys (proc l)) from if_pos lM]
      simp only [Frame.keys, Option.bind_some, Sum.getLeft?_inl]
      split_ifs with n
      · rw [q2]; exact if_pos rfl
      · exact absurd ⟨by rw [q1, (h.proc l lM).1], (h.proc l lM).2⟩ n)
    have hJ : p.f s + 1 ≤ #((M.erase i).erase l₀) := by rw [card_erase_of_mem hl, card_erase_of_mem hi]; omega
    have e := held l₀ hl
    rw [← through_poly (g := at' (p.f s) cf) ⟨_, fun _ => rfl⟩ hJ l₀, through_congr (y' := fun l => (hshare z₀ r i l).1)
      fun l a => by rw [← held l (mem_of_mem_erase a)]; simp [pt, ne_of_mem_erase a],
      through_poly (poly_row hw h.members.ge h.many hi) hJ] at e
    simpa [pt, r] using e
end General

section Top
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Sd Cn EK DK Ct VK : Type} {k : ℕ} {Y α : Type}
  [Fintype VK] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} {Dg Ss SK O Rn Sg : Type}
  [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G]
  [Nonempty G] [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd] [Nonempty Sd]
  [Fintype Cn] [Nonempty Cn] [Fintype Ss] [Nonempty Ss] {N B : ℕ} {ε η : ℝ}
  {Gs Lg : Type} [Fintype Gs] [Nonempty Gs] [Fintype Lg] [Nonempty Lg]
  (sig : Option (Pr ⊕ P) → Sig Ss VK SK (Msg w Dg O) Rn Sg) (real : Bool) (kem : Kem Sd Cn EK DK Ct K)
  (hw : w.Ok N B ε η) {proc : F → Pr} {s : S} (h : Team w proc (p.committee s) s) (c : Code w Dg)
  (hk : ∀ sd m, kem.decaps (kem.keygen sd).2 (kem.encaps (kem.keygen sd).1 m).1 = (kem.encaps (kem.keygen sd).1 m).2)
  (one : ∀ π, proc (w.point π) = π) (s₀ : Sg) (c₀ : Rn)
include hw h c hk one
variable (Y Gs Lg) in
/-- If the scheme accepts every signature, then after one vote a key that an honest party derives passes on a final table and gives another value
than the party's own. Nobody is corrupt, and each final table belongs to a run with a record. -/
theorem false_field (hf : AllFind w) (all : ∀ b v m g, (sig b).verify v m g) (att : ∀ π, w.attempt π = s) {j : F}
    (hj : j ∈ p.committee s) {v : V} (ct : Ct) {e : p.Pad v} (he : e ≠ 0) :
    xPlay (Gs := Gs) (Lg := Lg) sig real kem
      ((shifter Y w Dg Ss O proc s₀ c₀ s j v ct e).via fun x => Seeded.askX (.signed x))
      (fun _ _ z σ => FalseField z σ ∧ σ.book.corrupt = ∅ ∧ ∀ t ∈ σ.fixed, ∃ r D, Of z σ r D t.1) = 1 := by
  rw [xplay_lifted (W := fun _ => True) real kem sig fun d => ?_, share_true]
  obtain ⟨o, r, a⟩ := shifter_runs (real := real) (sig := sig) (sd := (expand d).2) (z := (expand d).1.2) (s₀ := s₀)
    (c₀ := c₀) (frame_ok kem hw hk d) hf ⟨h.proc, h.sub, h.many⟩
    ⟨c.free, c.free_out, c.free_inj, c.label, c.read, c.read_label, c.label', c.read', c.read_label'⟩ all one att rfl rfl
    hj ct he
  exact ⟨o, r, iff_true_intro a⟩
variable (Y Gs Lg) in
/-- If the check of a dealing reads no value, one corrupt dealer leaves points that lie on no polynomial of degree f,
under any scheme whose honest signatures verify. -/
theorem bent_points (blind : ∀ g, w.base.check g = 0) (hN : p.f s + 2 < #(p.committee s))
    (inj : Set.InjOn (p.party s) (p.committee s))
    (ok : ∀ b s m c, (sig b).verify ((sig b).keygen s).1 m ((sig b).sign ((sig b).keygen s).2 m c)) {i l₀ : F}
    (hi : i ∈ p.committee s) (hl : l₀ ∈ (p.committee s).erase i) (hs : l₀ ∉ w.base.streamed s (p.committee s) i)
    {ζ : p.Row} (hζ : ζ ≠ 0) :
    xPlay (Gs := Gs) (Lg := Lg) sig real kem
      ((bender Y w Dg Ss O sig proc s₀ c₀ s i l₀ ζ).via fun x => Seeded.askX (.signed x))
      (fun _ _ _ σ => Bent σ ∧ σ.book.corrupt = {p.party s i}) = 1 := by
  rw [xplay_lifted (W := fun _ => True) real kem sig fun d => ?_, share_true]
  obtain ⟨o, r, a⟩ := bender_runs (real := real) (sig := sig) (sd := (expand d).2) (z := (expand d).1.2) (s₀ := s₀)
    (c₀ := c₀) (frame_ok kem hw hk d) ⟨h.proc, h.sub, h.many⟩
    ⟨c.free, c.free_out, c.free_inj, c.label, c.read, c.read_label, c.label', c.read', c.read_label'⟩ blind hN inj ok one
    rfl rfl hi hl hs hζ
  exact ⟨o, r, iff_true_intro a⟩
end Top

variable {U V : Type} [Fintype U] [Fintype V] [Nonempty V] (row : U → V) (keyed : V → Prop)
local instance (priority := high) : DecidableEq Zp := fun a b => propDecidable (a = b)
/-- The frame of 25 parties with a check that reads no value, and a scheme under which every signature verifies. -/
def unchecked := { wide Unit row keyed with base := { (wide Unit row keyed).base with check := fun _ => 0 } }
def lax (M : Type) : Sig Key Key Key M Unit Unit := ⟨fun s => (s, s), fun _ _ _ => (), fun _ _ _ => True⟩
theorem unchecked_ok : (unchecked row keyed).Ok 25 3268760 (1 / 3329 ^ 21) 1 :=
  have z := wide_ok Unit row keyed
  ⟨z.setup, z.quorum, z.point, z.exact, ⟨zero_le_one, fun _ _ _ =>
    div_le_one_of_le₀ (by exact_mod_cast card_le_univ _) (Nat.cast_nonneg _)⟩, z.streamed, z.low, z.sound, z.slots, z.flat⟩
theorem team25 : Team (wide Unit row keyed) procOf (pts 25) () :=
  ⟨fun j hj => ⟨rfl, by simp [procOf, wide, hj]⟩, Subset.refl _, by rw [card_pts le_rfl]; change 17 ≤ 25; norm_num⟩
/-- The event is met among 25 parties with a toy KEM and the scheme that accepts all, for each digest function H. -/
theorem false_field_met (hV : Fintype.card V ≤ 2 ^ 15) (real : Bool)
    (H : Signable (wide Unit row keyed) Digest ⊕ Unit → Digest) :
    ∃ 𝒜 : XAdversary (wide Unit row keyed) Digest Key Key (Unit ⊕ Unit) Unit Unit Key Long Unit,
      xPlay (hashing (fun _ => lax (Digest ⊕ Unit)) H) real toyKem 𝒜
        (fun _ _ z σ => FalseField z σ ∧ σ.book.corrupt = ∅ ∧ ∀ t ∈ σ.fixed, ∃ r D, Of z σ r D t.1) = 1 := by
  have z := (sizes_met Unit row keyed (by simp) hV Unit).1
  obtain ⟨c⟩ := Real.exists_code (Dg := Digest) z.ok (by rw [ZMod.card]; norm_num) z.fits.1 z.fits.2
  exact ⟨_, false_field Key Key Long _ real toyKem z.ok (team25 row keyed) c (fun _ _ => rfl)
    (fun π => Prod.ext rfl (by simp [procOf, wide])) () ()
    (fun _ _ => ⟨decoder_finds _, decoder_finds _, decoder_finds _⟩) (fun _ _ _ _ => trivial) (fun _ => rfl)
    (mem_pts 0 (by norm_num)) (v := choice ‹_›) 0 (e := (1, 0)) fun e =>
      one_ne_zero (congrFun (congrArg Prod.fst e) ⟨0, (by decide : 0 < 21)⟩)⟩
/-- This frame meets the session's premises at η = 1, where the term Split bounds nothing, and the points are bent for each H. -/
theorem bent_met (hV : Fintype.card V ≤ 2 ^ 15) (real : Bool)
    (H : Signable (unchecked row keyed) Digest ⊕ Unit → Digest) :
    (unchecked row keyed).Ok 25 3268760 (1 / 3329 ^ 21) 1 ∧ ∃ 𝒜 : XAdversary (unchecked row keyed) Digest Key Key
      (Unit ⊕ Unit) Unit (Option (Key × (Digest ⊕ Unit))) Key Long Unit,
      xPlay (hashing (fun _ => toySig _) H) real toyKem 𝒜 (fun _ _ _ σ => Bent σ ∧ σ.book.corrupt = {1}) = 1 := by
  have z := (sizes_met Unit row keyed (by simp) hV Unit).1
  have k := unchecked_ok row keyed
  obtain ⟨c⟩ := Real.exists_code (Dg := Digest) k (by rw [ZMod.card]; norm_num) z.fits.1 z.fits.2
  have hi : (1 : Zp) ∈ pts 25 := by simpa using mem_pts 0 (by norm_num : 0 < 25)
  obtain ⟨a1, a2⟩ := k.streamed () (pts 25) 1 hi (by rw [card_pts le_rfl]; change 8 < 25; norm_num)
  obtain ⟨l, l1, l2⟩ := exists_mem_notMem_of_card_lt_card (s := (unchecked row keyed).base.streamed () (pts 25) 1)
    (t := (pts 25).erase 1) (by rw [a2, card_erase_of_mem hi, card_pts le_rfl]; change 8 < 24; norm_num)
  have t := team25 row keyed
  exact ⟨k, _, bent_points Key Key Long (hashing (fun _ => toySig (Digest ⊕ Unit)) H) real toyKem k ⟨t.proc, t.sub, t.many⟩ c
    (fun _ _ => rfl) (fun π => Prod.ext rfl (by simp [procOf, wide, unchecked])) none () (fun _ => rfl)
    (by change 8 + 2 < #(pts 25); rw [card_pts le_rfl]; norm_num) (fun _ _ _ _ e => e) (fun _ _ _ _ => rfl) hi l1 l2
    (ζ := (fun _ => ((1, 0), 0), 0)) fun e => one_ne_zero
      (congrFun (congrArg (·.1 (choice ‹Nonempty V›) |>.1.1) e) ⟨0, (by decide : 0 < 21)⟩)⟩
end Seed.Witness.Whole
