import Seed.Statement.PhaseKem
import Seed.Proof.PhaseKemLocal
/-! # Worlds: secrets, a KEM and tables; the places that a call reads; worlds that read alike answer alike -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Host
open Classical Finset
variable {F : Type} [Field F] {τ : Types} {g g' : Host F τ} {σ : Scene F τ} {j : F} {x : Inbox F τ}
theorem round_congr (h1 : g'.out σ j x = g.out σ j x) (h2 : g'.Jammed σ j x ↔ g.Jammed σ j x)
    (h3 : g'.Timely σ j x ↔ g.Timely σ j x) (h4 : g'.heard σ j x = g.heard σ j x)
    (h5 : nameOf g'.plan (σ.mem j) = nameOf g.plan (σ.mem j)) (h6 : g'.family σ = g.family σ)
    (h7 : g'.filtered σ x = g.filtered σ x := by rfl) :
    g'.step σ (.round j x) = g.step σ (.round j x) := by
  simp only [step, h1, h2, h3, h4, h5, h6, h7]
theorem step_none (h : g.out σ j x = none) : g.step σ (.round j x) = σ := by rw [step, h]
theorem fix_exposed {t} : (g.step σ (.fix t)).exposed = σ.exposed := by rw [step]; split_ifs <;> rfl
attribute [local irreducible] out in
theorem step_cases {a : Act F τ} {σ'} (h : g.step σ a = σ') :
    (σ'.mem = σ.mem ∧ σ'.log = σ.log ∧ σ.corrupt ⊆ σ'.corrupt ∧ (∀ j x o, a = .round j x → g.out σ j x ≠ some o) ∧
      (σ'.exposed = σ.exposed ∨ ∃ j ∈ g.plan.committee, j ∈ σ'.corrupt ∧ σ'.exposed = insert j σ.exposed)) ∨
    ∃ j x m o, a = .round j x ∧ g.out σ j x = some (m, o) ∧ σ'.mem = Function.update σ.mem j m ∧
      σ'.log = (o.map fun y => (j, y.1, y.2.1)).toList ++ σ.log ∧ σ'.corrupt = σ.corrupt ∧ σ'.exposed = σ.exposed := by
  rcases a with j | j | ⟨j, x⟩ | t <;> rw [step] at h
  · split_ifs at h with c1 c2 <;> subst h
    · exact .inl ⟨rfl, rfl, subset_insert _ _, (fun _ _ _ e => by cases e), .inl rfl⟩
    · exact .inl ⟨rfl, rfl, subset_insert _ _, (fun _ _ _ e => by cases e), .inr ⟨j, c2.1, mem_insert_self _ _, rfl⟩⟩
    · exact .inl ⟨rfl, rfl, Subset.rfl, (fun _ _ _ e => by cases e), .inl rfl⟩
  · subst h
    exact .inl ⟨rfl, rfl, Subset.rfl, (fun _ _ _ e => by cases e), .inl rfl⟩
  · rcases e : g.out σ j x with _ | ⟨m, o⟩ <;> rw [e] at h <;> subst h
    · refine .inl ⟨rfl, rfl, Subset.rfl, fun j' x' o a b => ?_, .inl rfl⟩
      obtain ⟨rfl, rfl⟩ := Act.round.inj a
      cases e.symm.trans b
    · exact .inr ⟨j, x, m, o, rfl, e, rfl, rfl, rfl, rfl⟩
  · split_ifs at h <;> subst h <;> exact .inl ⟨rfl, rfl, Subset.rfl, (fun _ _ _ e => by cases e), .inl rfl⟩
end Seed.Phase.Host
namespace Seed.Phase.Real
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct α : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct] {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}

/-- The plan, but for its KEM. -/
def pl (w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f) : Plan F w.τ := (withKem w w.seed w.base.kem).plan
/-- Decapsulation may depend on the call, as it does in the reduction. -/
structure World (w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f) (Sd Cn : Type) where
  x : Secrets F Bs Sd Cn EK f
  pk : KeyAt F Bs f → EK
  enc : EK → CoinAt F Bs EK f → Ct × K
  dec : KCall w.toCore → KeyAt F Bs f → Ct → K
  z : Oracles w.toCore

variable (W W' : World w Sd Cn) (σ : Scene F w.τ) (u : KCall w.toCore)
namespace World
def kem : Keyed F Bs EK Ct K f := ⟨fun a => (W.pk a, a), W.enc, W.dec u⟩
abbrev plan : Plan F w.τ := (pl w).on (W.kem u)
def tab : Tables F w.τ := ⟨fun n i s => (n, i, s), fun r i s j => (r, i, s, j), W.z.1.1, W.z.1.2, W.z.2.1, W.z.2.2⟩
def serve : u.Reply Sd Cn × Scene F w.τ := serveK W.x (W.kem u) W.z u σ
def after (xs : List (KCall w.toCore)) : Scene F w.τ :=
  xs.foldr (fun u σ => (W.serve σ u).2) { mem := fun _ => { out := w.first } }
def ans (xs : List (KCall w.toCore)) (u : KCall w.toCore) : u.Reply Sd Cn := (W.serve (W.after xs) u).1
def at' (n : Name F f) (i : F) (o : Option Bs) : Bs := o.getD (W.x.1 n i)
def key (n : Name F f) (i : F) : EK := W.pk (n, i, W.x.1 n i)
def Read (n : Name F f) (i : F) : Prop := i ∈ σ.exposed ∨ (i, .name n, .reveal (W.x.1 n i)) ∈ σ.log
end World

def Counts (c : Ctx w.τ) (s : Step) (i : F) (b : Body F w.τ) : Prop :=
  b.step = s ∧ True ∧ (i ∈ σ.exposed ∨ (i, c, b) ∈ σ.log)
def fil (x : Inbox F w.τ) : Inbox F w.τ := (fun s i => (x.1 s i).filter fun y => Counts σ y.1 s i y.2.1,
  fun s i => (x.2 s i).filter fun y => Counts σ y.1 s i y.2)
def hear (j : F) (x : Inbox F w.τ) : Step → F → Option (Got F w.τ) := (view (pl w) (σ.mem j) (fil σ x)).1
def seeds (j : F) (x : Inbox F w.τ) : F → Option Bs := seedsIn (pl w) (σ.mem j) (hear σ j x)
def Allowed (j : F) : Prop :=
  j ∈ w.base.committee \ w.first ∧ j ∉ σ.corrupt ∧ (j ∉ σ.wiped ∨ (σ.mem j).last = some .gatherKeys)
/-- The run in which a round acts. -/
def rn (j : F) (x : Inbox F w.τ) : w.τ.Run := (nameOf (pl w) (σ.mem j),
  if (σ.mem j).last = some .join then joinsIn (pl w) (σ.mem j) (hear σ j x) else (runOf (pl w)
    (if (σ.mem j).last = some .reveal then catchUp (pl w) (σ.mem j) (fil σ x) else σ.mem j)).2)
def World.out (j : F) (x : Inbox F w.τ) : Out F w.τ := if Allowed σ j then
  round (W.plan (.act (.round j x))) W.tab (envOf w W.x.1 j) (σ.mem j) (fil σ x) else none
def World.Deals (j : F) (x : Inbox F w.τ) : Prop :=
  Phase.Deals (W.plan (.act (.round j x))) W.tab (envOf w W.x.1 j) (σ.mem j) (hear σ j x)
def World.Making (j : F) (x : Inbox F w.τ) : Prop := W.Deals σ j x ∨ (σ.mem j).last = some .deal
def Showing (j : F) (x : Inbox F w.τ) : Prop := Allowed σ j ∧ Reveals (pl w) (envOf w w.seed j) (σ.mem j) (fil σ x)

variable (w) in
/-- A place that a call reads. A seed none is the party's true one. -/
inductive Op
  | pk (n : Name F f) (i : F) (o : Option Bs) | vals (r : w.τ.Run) (i : F) (o : Option Bs)
  | enc (ek : EK) (r : w.τ.Run) (i : F) (o : Option Bs) (j : F) | dec (n : Name F f) (j : F) (o : Option Bs) (c : Ct)
  | val (κ : K)
inductive Reads : KCall w.toCore → Op w → Prop
  | pk {j x} : Allowed σ j → ((σ.mem j).last = none ∧ (σ.mem j).batch.val ≤ f ∧ #(σ.mem j).out ≤ f ∧
      j ∈ active (pl w) (σ.mem j)) ∨
      (σ.mem j).last = some .join → Reads (.act (.round j x)) (.pk (rn σ j x).1 j none)
  | vals {j x} : Allowed σ j → W.Making σ j x → Reads (.act (.round j x)) (.vals (rn σ j x) j none)
  | enc {j x l ek} : Allowed σ j → W.Making σ j x → Sends (pl w) (active (pl w) (σ.mem j)) j l →
      (rn σ j x).2 l = some ek →
      Reads (.act (.round j x)) (.enc ek (rn σ j x) j none l)
  | dec {j x i b p c} : Allowed σ j → (σ.mem j).last = some .deal → i ∈ w.base.committee →
      hear σ j x .deal i = some (b, some p, c) → Reads (.act (.round j x)) (.dec (rn σ j x).1 j none p.1)
  | pk' {j x i s} : (σ.mem j).last = some .reveal → seeds σ j x i = some s →
      Reads (.act (.round j x)) (.pk (rn σ j x).1 i (some s))
  | vals' {j x i s} : (σ.mem j).last = some .reveal → seeds σ j x i = some s →
      Reads (.act (.round j x)) (.vals (rn σ j x) i (some s))
  | enc' {j x i s l ek} : (σ.mem j).last = some .reveal → seeds σ j x i = some s →
      (rn σ j x).2 l = some ek → Reads (.act (.round j x)) (.enc ek (rn σ j x) i (some s) l)
  | dec' {j x i s l s' ek} : (σ.mem j).last = some .reveal → seeds σ j x i = some s →
      seeds σ j x l = some s' → (rn σ j x).2 l = some ek →
      Reads (.act (.round j x)) (.dec (rn σ j x).1 l (some s') (W.enc ek (rn σ j x, i, s, l)).1)
  | val {r b i j κ} : Reads (.hashStream r b i j κ) (.val κ)
def Streams (κ κ' : K) : Prop := ∀ r b i j, W'.z.2.1 r b i j κ' = W.z.2.1 r b i j κ
def Agree : Op w → Prop
  | .pk n i o => W'.pk (n, i, W'.at' n i o) = W.pk (n, i, W.at' n i o)
  | .vals r i o => W'.z.1.1 r i (W'.at' r.1 i o) = W.z.1.1 r i (W.at' r.1 i o) ∧
      W'.z.1.2 r i (W'.at' r.1 i o) = W.z.1.2 r i (W.at' r.1 i o)
  | .enc ek r i o j => let c := W.enc ek (r, i, W.at' r.1 i o, j); let c' := W'.enc ek (r, i, W'.at' r.1 i o, j)
      c'.1 = c.1 ∧ Streams W W' c.2 c'.2 ∧ (o.isSome → c'.2 = c.2)
  | .dec n j o c => let a := W.dec u (n, j, W.at' n j o) c; let a' := W'.dec u (n, j, W'.at' n j o) c
      Streams W W' a a' ∧ (o.isSome → a' = a)
  | .val κ => Streams W W' κ κ
def Tells : KCall w.toCore → Prop
  | .act (.round j x) => Showing σ j x → W'.x.1 (rn σ j x).1 j = W.x.1 (rn σ j x).1 j
  | .peek (.dealt r i s) => W'.z.1.1 r i s = W.z.1.1 r i s ∧ W'.z.1.2 r i s = W.z.1.2 r i s
  | .peek (.keySeed a) => W'.x.2.1 a = W.x.2.1 a
  | .peek (.coins a) => W'.x.2.2 a = W.x.2.2 a
  | .peek (.seed n i) => W'.x.1 n i = W.x.1 n i ∨ (¬ W.Read σ n i ∧ ¬ W'.Read σ n i)
  | _ => True
def Akin : Prop := (∀ o, Reads W σ u o → Agree W W' u o) ∧ Tells W W' σ u

variable {W W' σ u} {j : F} {x : Inbox F w.τ} {xs ys : List (KCall w.toCore)}
theorem rn_deal (h : (σ.mem j).last = some .deal) : rn σ j x = runOf (pl w) (σ.mem j) := by
  unfold rn; rw [h, if_neg nofun, if_neg nofun]; rfl
theorem name_catchUp {m : Member F w.τ} : nameOf (pl w) (catchUp (pl w) m x) = nameOf (pl w) m := by
  obtain ⟨_, _, _, e, -⟩ := catchUp_eq (pl w) m x; rw [e]; rfl
theorem rn_reveal (h : (σ.mem j).last = some .reveal) :
    rn σ j x = runOf (pl w) (catchUp (pl w) (σ.mem j) (fil σ x)) := by
  unfold rn; rw [h, if_neg nofun, if_pos rfl]; exact Prod.ext name_catchUp.symm rfl
theorem rn_join (h : (σ.mem j).last = some .join) :
    rn σ j x = (nameOf (pl w) (σ.mem j), joinsIn (pl w) (σ.mem j) (hear σ j x)) := Prod.ext rfl (if_pos h)
theorem host_out : (host w W.x.1 (W.kem (.act (.round j x))) W.z).out σ j x = W.out σ j x :=
  if_congr Iff.rfl rfl rfl
attribute [local irreducible] catchUp
theorem out_congr (hw : W'.z.2.2 = W.z.2.2) (h : Akin W W' σ (.act (.round j x))) : W'.out σ j x = W.out σ j x := by
  refine ite_congr rfl (fun a => ?_) fun _ => rfl
  have mk : ∀ i o fr, fr.name = (rn σ j x).1 → fr.joins = (rn σ j x).2 →
      Reads W σ (.act (.round j x)) (.vals (rn σ j x) i o) → (∀ l ek, Sends (pl w) fr.active i l → (rn σ j x).2 l =
          some ek →
      Reads W σ (.act (.round j x)) (.enc ek (rn σ j x) i o l)) → Makes (W.plan (.act (.round j x)))
      (W'.kem (.act (.round j x))) W.tab W'.tab fr i (W.at' (rn σ j x).1 i o) (W'.at' (rn σ j x).1 i o) := by
    rintro i o ⟨n, A, J⟩ rfl rfl h1 h2
    exact ⟨fun l ek d e => ⟨(h.1 _ (h2 l ek d e)).1, fun b => (h.1 _ (h2 l ek d e)).2.1 _ b i l⟩, (h.1 _ h1).1,
      (h.1 _ h1).2⟩
  refine round_on (q := W.plan (.act (.round j x))) (κ := W'.kem (.act (.round j x))) hw rfl rfl
    (fun c => h.1 _ (.pk a c)) (fun c => h.2 ⟨a, c⟩) (fun c => ?_) (fun c => ⟨?_, fun i hi b y d e => ?_⟩)
    fun c => catchUp_on (q := pl w).symm ▸ fun i s e => ⟨?_, ?_, fun l s' d e' hd => ?_⟩
  · exact mk j none _ rfl (by rw [rn_join c.1]; rfl) (.vals a (.inl c)) fun _ _ => .enc a (.inl c)
  · exact mk j none _ rfl (by rw [rn_deal c]; rfl) (.vals a (.inr c)) fun _ _ => .enc a (.inr c)
  · exact fun t i' => (h.1 _ (.dec a c (mem_sdiff.1 hi).1 e)).1 _ t i' j
  · have := h.1 _ (.pk' c e)
    rw [rn_reveal c] at this
    exact this
  · exact mk i (some s) _ (by rw [rn_reveal c]; rfl) (by rw [rn_reveal c]; rfl) (.vals' c e) fun _ _ _ => .enc' c e
  · obtain ⟨ek, he, rfl⟩ := Option.map_eq_some_iff.1 hd
    have r := rn_reveal (x := x) c
    have := (h.1 _ (.dec' c e e' (by rw [r]; exact he))).1
    rw [r] at this
    exact fun t i' => this _ t i' l
variable (W σ j x) in
def Jam : Prop := (σ.mem j).last = some .reveal ∧ ∃ i l s s', seeds σ j x i = some s ∧ seeds σ j x l = some s' ∧
  (rn σ j x).2 i = some (W.pk ((rn σ j x).1, i, s)) ∧
  (rn σ j x).2 l = some (W.pk ((rn σ j x).1, l, s')) ∧ i ≠ l ∧ W.dec (.act (.round j x)) ((rn σ j x).1, l, s')
    (W.enc (W.pk ((rn σ j x).1, l, s')) (rn σ j x, i, s, l)).1 ≠ (W.enc (W.pk ((rn σ j x).1, l, s'))
        (rn σ j x, i, s, l)).2
theorem jam_iff : (host w W.x.1 (W.kem (.act (.round j x))) W.z).Jammed σ j x ↔ Jam W σ j x := by
  have e : catchUp (host w W.x.1 (W.kem (.act (.round j x))) W.z).plan (σ.mem j)
      ((host w W.x.1 (W.kem (.act (.round j x))) W.z).filtered σ x) = catchUp (pl w) (σ.mem j) (fil σ x) :=
    catchUp_on (q := pl w) (κ := W.kem _)
  unfold Host.Jammed
  dsimp only
  rw [e]
  refine and_congr_right fun c => ?_
  have r := rn_reveal (x := x) c
  have r2 : (rn σ j x).1 = nameOf (pl w) (σ.mem j) := rfl
  rw [r2, r]
  exact ⟨fun ⟨i, l, s, a, s', b, d⟩ => ⟨i, l, s, s', a, b, d⟩, fun ⟨i, l, s, s', a, b, d⟩ => ⟨i, l, s, a, s', b, d⟩⟩
theorem jammed_congr (h : Akin W W' σ (.act (.round j x))) :
    (host w W'.x.1 (W'.kem (.act (.round j x))) W'.z).Jammed σ j x ↔
      (host w W.x.1 (W.kem (.act (.round j x))) W.z).Jammed σ j x := by
  rw [jam_iff, jam_iff]
  refine and_congr_right fun c => exists₄_congr fun i l s s' => and_congr_right fun s1 => and_congr_right fun s2 => ?_
  rw [show W'.pk ((rn σ j x).1, l, s') = W.pk ((rn σ j x).1, l, s') from h.1 _ (.pk' c s2),
    show W'.pk ((rn σ j x).1, i, s) = W.pk ((rn σ j x).1, i, s) from h.1 _ (.pk' c s1)]
  refine and_congr_right fun _ => and_congr_right fun b => and_congr_right fun _ => not_congr ?_
  have a1 := h.1 _ (.enc' c s1 b)
  rw [show (W'.enc _ (_, i, s, l)).1 = _ from a1.1, show (W'.enc _ (_, i, s, l)).2 = _ from a1.2.2 rfl]
  exact Eq.congr ((h.1 _ (.dec' c s1 s2 b)).2 rfl) rfl
theorem serve_congr (hw : W'.z.2.2 = W.z.2.2) (h : Akin W W' σ u) : W'.serve σ u = W.serve σ u := by
  rcases u with (j | j | ⟨j, x⟩ | t) | (⟨r, i, s⟩ | a | a | ⟨n, i⟩ | _) | ⟨r, b, i, j, κ⟩ | ⟨r, b, i, d⟩
  · rfl
  · rfl
  · have e := out_congr hw h
    rw [← host_out, ← host_out] at e
    exact Prod.ext (congrArg (Option.map Prod.snd) e) (Host.round_congr e (jammed_congr h) Iff.rfl rfl rfl rfl)
  · rfl
  · exact Prod.ext (Prod.ext h.2.1 h.2.2) rfl
  · exact Prod.ext h.2 rfl
  · exact Prod.ext h.2 rfl
  · refine Prod.ext ?_ rfl
    change (if W'.Read σ n i then some (W'.x.1 n i) else none) = if W.Read σ n i then some (W.x.1 n i) else none
    rcases h.2 with e | e
    · unfold World.Read; rw [e]
    · rw [if_neg e.1, if_neg e.2]
  · rfl
  · exact Prod.ext (h.1 _ .val r b i j) rfl
  · exact Prod.ext (congrFun (congrFun (congrFun (congrFun hw r) b) i) d) rfl
theorem after_cons : W.after (u :: xs) = (W.serve (W.after xs) u).2 := rfl
theorem after_congr (hw : W'.z.2.2 = W.z.2.2) (h : ∀ u ys, u :: ys <:+ xs → Akin W W' (W.after ys) u) :
    W'.after xs = W.after xs := by
  induction xs with
  | nil => rfl
  | cons u xs ih => rw [after_cons, after_cons, ih fun v ys a => h v ys (a.trans (List.suffix_cons _ _)),
      serve_congr hw (h u xs List.suffix_rfl)]
theorem ans_congr (hw : W'.z.2.2 = W.z.2.2) (h : ∀ v ys, v :: ys <:+ u :: xs → Akin W W' (W.after ys) v) :
    W'.ans xs u = W.ans xs u := by
  unfold World.ans
  rw [after_congr hw fun v ys a => h v ys (a.trans (List.suffix_cons _ _)), serve_congr hw (h u xs List.suffix_rfl)]

/-- A call either leaves members and log, or is a round with a new state and post. -/
theorem step_cases {σ'} (h : (W.serve σ u).2 = σ') :
    (σ'.mem = σ.mem ∧ σ'.log = σ.log ∧ σ.corrupt ⊆ σ'.corrupt ∧ (∀ j x o, u = .act (.round j x) → W.out σ j x ≠ some
        o) ∧
      (σ'.exposed = σ.exposed ∨ ∃ j ∈ w.base.committee, j ∈ σ'.corrupt ∧ σ'.exposed = insert j σ.exposed)) ∨
    ∃ j x m o, u = .act (.round j x) ∧ W.out σ j x = some (m, o) ∧ σ'.mem = Function.update σ.mem j m ∧
      σ'.log = (o.map fun y => (j, y.1, y.2.1)).toList ++ σ.log ∧ σ'.corrupt = σ.corrupt ∧ σ'.exposed = σ.exposed := by
  rcases u with a | a | _ | _
  · rcases Host.step_cases (g := host w W.x.1 (W.kem (.act a)) W.z) (a := a) h with
      ⟨h1, h2, h3, h4, h5⟩ | ⟨j, x, m, o, h1, h2, h3⟩
    · refine .inl ⟨h1, h2, h3, fun j x o e => ?_, h5⟩
      obtain rfl := KCall.act.inj e
      rw [← host_out]
      exact h4 j x o rfl
    · subst h1
      exact .inr ⟨j, x, m, o, rfl, host_out.symm.trans h2, h3⟩
  all_goals subst h; exact .inl ⟨rfl, rfl, Subset.rfl, (fun _ _ _ e => by cases e), .inl rfl⟩
end Seed.Phase.Real
