import NistP.GoSmall.Asm.Spec
import NistP.GoSmall.Check.Blocks
import Mathlib.Data.Nat.ModEq
import Isa.ReachLemmas
import Isa.Sym.Sound
import Isa.Sym.ValidLemmas
import NistP.Word.NormSound
/-! # From checked jobs to runs -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

variable {env : Env} {p : Program} {β : Nat → W}

theorem plus (a : W) (i j : Nat) : a + .ofNat 64 i + .ofNat 64 j = a + .ofNat 64 (i + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem toNat_plus {a : W} {i : Nat} (h : a.toNat + i < 2 ^ 64) : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem plus_inj {a b : W} {i j : Nat} (h : a.toNat + i < 2 ^ 64) (k : b.toNat + j < 2 ^ 64)
    (e : a + BitVec.ofNat 64 i = b + .ofNat 64 j) : a.toNat + i = b.toNat + j := by
  rw [← toNat_plus h, ← toNat_plus k, e]

theorem byte_word (m : Mem) (a : W) (i j : Nat) (h : j < 8) : byteOf [word m a i] j = m (a + .ofNat 64 (8 * i + j)) :=
  (wd_cellIs (β := fun _ => a) [⟨0, 0, 8 * i + 8, false⟩] m 0 i _ (List.mem_singleton.2 rfl) j h ⟨rfl, Nat.zero_le _, by simp; omega⟩).symm

theorem word_congr {m m' : Mem} {a b : W} {i k : Nat}
    (h : ∀ j, j < 8 → m' (a + .ofNat 64 (8 * i + j)) = m (b + .ofNat 64 (8 * k + j))) : word m' a i = word m b k :=
  Abi.eq_of_bytes _ _ fun j hj => by rw [byte_word _ _ _ _ hj, byte_word _ _ _ _ hj, h j hj]

theorem cellIs_word (rs : List Region) (m : Mem) (b k : Nat) : CellIs β rs m b k (word m (β b) k) := wd_cellIs rs m b k

def total (g : Fn) : Calls := ⟨fun _ => g.eval ⟨fun _ _ => [], fun _ _ => True⟩, fun _ _ => True⟩

theorem noAsserts_pre {f : Fn} (h : noAsserts f = true) (F : Calls) (x : List W) : f.Pre F x := fun s hs => by
  have := List.all_eq_true.1 h s hs
  cases s <;> first | trivial | cases this

theorem noAsserts_eval {f : Fn} (h : noAsserts f = true) (F G : Calls) (x : List W) : f.eval F x = f.eval G x :=
  (eval_congr (k := 0) (List.all_eq_true.2 fun s hs => by
    have := List.all_eq_true.1 h s hs
    cases s <;> first | rfl | cases this) (fun _ h => absurd h (Nat.not_lt_zero _)) x).1

/-- What a checked job gives. -/
theorem runs_sound (hl : Loaded env p) {j : Nat → Job} {k exit q} (hu : (j k).uses = []) (h : runs p j k exit q = true) (F : Calls) :
    ∃ c f, c.entry = (j k).entry ∧ c.regions = (j k).regions ∧ c.aligns = (j k).aligns ∧ c.pre = (j k).pre ∧ c.pub = (j k).pub ∧
      c.exit = exit ∧ q c f = true ∧ Valid env p c (f.eval F) (f.Pre F) := by
  unfold runs at h
  split at h
  · rename_i c f e
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a9⟩ := h
    exact ⟨c, f, a1, a2, a3, a4, a5, a6, a9, check_sound hl e (by rw [hu]; nofun)⟩
  · cases h

theorem conds_pre {f : Fn} (h : noApps f = true) (F : Calls) (x : List W) (k : ∀ v ∈ (conds f).eval F x, v ≠ 0) : f.Pre F x := fun s hs => by
  have := List.all_eq_true.1 h s hs
  cases s <;> first | trivial | cases this | skip
  exact k _ (List.mem_map.2 ⟨_, List.mem_filterMap.2 ⟨_, hs, rfl⟩, rfl⟩)

def topOf (w : W) : Bool := w.ext 63 1 != 0
theorem byTop_pre {f : Fn} {top} (h : byTop f top = true) (F : Calls) (x : List W) (e : top = topOf (x.getD 0 0)) : f.Pre F x := by
  simp only [byTop, Bool.and_eq_true, decide_eq_true_eq] at h
  refine conds_pre h.1.1 F x ?_
  rw [sameFn_sound (Inlines.nil F) h.2 x]
  have n := h.1.2
  generalize f.nIn = k at n
  have sat := (topRef k top).nodes_sat F x (by simp [topRef, wfBody, Stmt.atoms, Atom.lt, Stmt.width]; omega)
  have inp := (topRef k top).nodes_in F x 0 n
  simp only [Fn.eval]
  generalize (topRef k top).nodes F.fn x = σ at sat inp
  simp only [topRef, Sat, Stmt.Sat, Stmt.width, Atom.eval, Op.eval, Nat.add_assoc, Nat.reduceAdd] at sat ⊢
  obtain ⟨s0, s1, s2, -⟩ := sat
  rw [← inp, topOf, ← s0] at e
  subst e
  simp only [List.map_cons, List.map_nil, List.forall_mem_singleton, Atom.eval]
  split <;> simp_all [W.ofBool]

theorem allWith_spec {α β : Type} {q : α → β → Bool} : ∀ {l ks}, allWith q l ks = true → ∀ a ∈ l, ∃ k, q a k = true
  | b :: _, k :: _, h, a, m => by
    rw [allWith, Bool.and_eq_true] at h
    rcases List.mem_cons.1 m with rfl | m
    exacts [⟨k, h.1⟩, allWith_spec h.2 a m]

theorem allWith_zip {α β : Type} {q : α → β → Bool} : ∀ {l ks}, allWith q l ks = true → ∀ a ∈ l, ∃ k, (a, k) ∈ l.zip ks ∧ q a k = true
  | b :: _, k :: _, h, a, m => by
    rw [allWith, Bool.and_eq_true] at h
    rcases List.mem_cons.1 m with rfl | m
    exacts [⟨k, .head _, h.1⟩, (allWith_zip h.2 a m).imp fun _ h => ⟨.tail _ h.1, h.2⟩]

def Known (σ : Nat → W) (t : Trie W) : Prop := ∀ i w, t.get i = some w → σ i = w

theorem Known.set {σ t i w} (h : Known σ t) (e : σ i = w) : Known σ (t.set i w) := fun j m g => by
  rw [Trie.get_set] at g
  split at g
  · cases g; subst_vars; rfl
  · exact h j m g

theorem Known.atom {σ t a w} (h : Known σ t) (e : knownAtom t a = some w) : a.eval σ = w := by
  cases a with
  | c v => cases e; rfl
  | n i => exact h i w e

theorem Known.cat {σ t} (h : Known σ t) : ∀ {l n}, knownCat t l = some n → catNat σ l = n
  | [], _, e => by cases e; rfl
  | s :: r, _, e => by
    unfold knownCat at e
    split at e
    · rename_i a b; cases e; rw [catNat, h.atom a, h.cat b]
    · cases e

theorem known_sound {F σ} : ∀ (l : List Stmt) (i t t'), Known σ t → Sat F σ i l → known l i t = some t' → Known σ t' ∧ Ok F σ l
  | [], _, _, _, h, _, e => by cases e; exact ⟨h, nofun⟩
  | .op o a b c :: r, i, t, t', h, S, e => by
    unfold known at e
    split at e
    · rename_i x y z
      exact (known_sound r _ _ _ (h.set (by rw [← h.atom x, ← h.atom y, ← h.atom z]; exact S.1)) S.2 e).imp id fun k => List.forall_mem_cons.2 ⟨trivial, k⟩
    · exact (known_sound r _ _ _ h S.2 e).imp id fun k => List.forall_mem_cons.2 ⟨trivial, k⟩
  | .cat l :: r, i, t, t', h, S, e => by
    unfold known at e
    split at e
    · rename_i x
      exact (known_sound r _ _ _ (h.set (by rw [← h.cat x]; exact S.1)) S.2 e).imp id fun k => List.forall_mem_cons.2 ⟨trivial, k⟩
    · exact (known_sound r _ _ _ h S.2 e).imp id fun k => List.forall_mem_cons.2 ⟨trivial, k⟩
  | .assert a :: r, i, t, t', h, S, e => by
    unfold known at e
    split at e
    · rename_i x
      split at e
      · cases e
      · exact (known_sound r _ _ _ h S.2 e).imp id fun k => List.forall_mem_cons.2 ⟨by rwa [Stmt.Ok, h.atom x], k⟩
    · cases e
  | .sel .. :: _, _, _, _, _, _, e | .app .. :: _, _, _, _, _, _, e => by cases e

theorem holdsAt_sound {f : Fn} {i v j l} (h : holdsAt f i v j l = true) (w : wfBody f.nIn f.body = true) (lt : i < f.nIn) (F : Calls) {x : List W}
    (e : x.getD i 0 = v) : f.Pre F x ∧ ∀ k (hk : k < l.length), (f.eval F x).getD (j + k) 0 = l[k] := by
  simp only [holdsAt, Option.any_eq_true, beq_iff_eq] at h
  obtain ⟨t, a, b⟩ := h
  have K := known_sound _ _ _ _ (Known.set (t := .nil) (fun _ _ g => by simp at g) ((f.nodes_in F x i lt).trans e)) (f.nodes_sat F x w) a
  refine ⟨K.2, fun k hk => ?_⟩
  have := congrArg (·[k]?) b
  simp only [List.getElem?_map, List.getElem?_take, hk, if_true, List.getElem?_drop, List.getElem?_eq_getElem hk, Option.map_some,
    Option.map_eq_some_iff] at this
  obtain ⟨a, ha, k'⟩ := this
  simp only [Fn.eval, List.getD_eq_getElem?_getD, List.getElem?_map, ha, Option.map_some, Option.getD_some]
  exact K.1.atom k'

theorem free_reg {c : Contract} {x y s s' l} (h : c.Post env p β x y s s') (f : free c l = true) : s'.reg l = s.reg l :=
  h.regs l fun v hv => by simpa using List.all_eq_true.1 f _ hv

def Hold (env : Env) (β : Nat → W) (l : List (Loc × Val)) (s : State) : Prop := ∀ e ∈ l, e.2.Is env β [] [] (s.reg e.1)

theorem closed_is {v : Val} (h : closed v = true) {x y x' y' w} (i : v.Is env β x y w) : v.Is env β x' y' w := by
  cases v <;> first | exact i | cases h

theorem gives_sound {c : Contract} {x y s s' before after} (h : c.Post env p β x y s s') (g : gives c before after = true)
    (b : Hold env β before s) : Hold env β after s' := fun e he => by
  have := List.all_eq_true.1 g e he
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at this
  rcases this with ⟨cl, m | ⟨f, m⟩⟩
  · exact closed_is cl (h.places _ m)
  · rw [free_reg h f]; exact b e m

theorem gives_closed {c : Contract} {before after} (g : gives c before after = true) : ∀ e ∈ after, closed e.2 = true := fun e he => by
  have := List.all_eq_true.1 g e he
  simp only [Bool.and_eq_true] at this
  exact this.1

theorem layout {c : Contract} {m : Mem} {others} (al : c.aligns = []) (hd : Constants env p m others)
    (hβ : ∀ j, j < p.data.length → β j = env.sym (.data j))
    (nw : ∀ r ∈ c.regions, (β r.base).toNat + r.hi ≤ 2 ^ 64)
    (sp : ∀ r ∈ c.regions, r.w = true → (∀ r' ∈ c.regions, r.base ≠ r'.base →
        (β r.base).toNat + r.hi ≤ (β r'.base).toNat + r'.lo ∨ (β r'.base).toNat + r'.hi ≤ (β r.base).toNat + r.lo) ∧
      ∃ x ∈ others, x.1.toNat ≤ (β r.base).toNat + r.lo ∧ (β r.base).toNat + r.hi ≤ x.1.toNat + x.2) :
    Layout env p c β ∧ DataIn p β m := by
  have lt {j d} (h : p.data[j]? = some d) := (List.getElem?_eq_some_iff.1 h).1
  refine ⟨⟨fun j d h => ⟨hβ j (lt h), by rw [hβ j (lt h)]; exact (hd j d h).1⟩, fun r hr => ?_, by rw [al]; nofun, fun r hr r' hr' w ne => ?_⟩,
    fun j d h o ho => by unfold addr; rw [hβ j (lt h)]; exact (hd j d h).2.2.1 o ho⟩
  · rcases List.mem_append.1 hr with h | h
    · obtain ⟨j, d, e, rfl⟩ := Abi.mem_dataRegions h
      simp only [Nat.zero_add]; rw [hβ j (lt e)]; exact (hd j d e).2.1
    · exact nw r h
  · rcases List.mem_append.1 hr with h | h
    · obtain ⟨j, d, e, rfl⟩ := Abi.mem_dataRegions h
      cases w
    · rcases List.mem_append.1 hr' with h' | h'
      · obtain ⟨j, d, e, rfl⟩ := Abi.mem_dataRegions h'
        obtain ⟨x, hx, l1, l2⟩ := (sp r h w).2
        have := (hd j d e).2.2.2 x hx
        simp only [Nat.zero_add, Nat.add_zero]; rw [hβ j (lt e)]
        unfold Apart at this; omega
      · exact (sp r h w).1 r' h' ne

/-- An event that is safe for a contract reads constants or lies in one of its own regions. -/
theorem safe_cases {c : Contract} {e : Event} (hβ : ∀ j, j < p.data.length → β j = env.sym (.data j)) (h : Event.Safe β (c.all p) e) :
    e.size = 0 ∨ ReadsConstants env p e ∨ ∃ r ∈ c.regions, ∃ o, r.lo ≤ o ∧ o + e.size ≤ r.hi ∧ e.addr = β r.base + .ofNat 64 o ∧
      (e.isStore = true → r.w = true) := by
  rcases h with h | ⟨r, hr, o, l1, l2, a, w⟩
  · exact .inl h
  · rcases List.mem_append.1 hr with h | h
    · obtain ⟨j, d, e', rfl⟩ := Abi.mem_dataRegions h
      refine .inr (.inl ⟨by simpa using w, j, d, e', o, l2, ?_⟩)
      rw [a, addr, Nat.zero_add, hβ j (List.getElem?_eq_some_iff.1 e').1]
    · exact .inr (.inr ⟨r, h, o, l1, l2, a, w⟩)

/-- Constants stay where memory changes inside the ranges that are apart from them only. -/
theorem Constants.keep {m m' : Mem} {others} (h : Constants env p m others) (nw : ∀ x ∈ others, x.1.toNat + x.2 ≤ 2 ^ 64)
    (k : ∀ a, m' a = m a ∨ ∃ x ∈ others, Among x.1 x.2 a) : Constants env p m' others := fun j d e => by
  obtain ⟨h1, h2, h3, h4⟩ := h j d e
  refine ⟨h1, h2, fun o ho => ?_, h4⟩
  rcases k (env.sym (.data j) + .ofNat 64 o) with k | ⟨x, hx, i, hi, k⟩
  · rw [k, h3 o ho]
  · have := plus_inj (by omega) (by have := nw x hx; omega) k
    have := h4 x hx
    unfold Apart at this; omega

theorem getD_range_map {α} (n i : Nat) (f : Nat → α) (d : α) (h : i < n) : ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, h]

theorem inlines_lane {g : Fn} (na : noAsserts g = true) : Inlines (total g) (Trie.nil.set 0 g) := fun i h e y => by
  rw [Trie.get_set] at e
  split at e
  · cases e; exact noAsserts_eval na _ _ y
  · simp at e

end NistP.GoSmall.Asm
