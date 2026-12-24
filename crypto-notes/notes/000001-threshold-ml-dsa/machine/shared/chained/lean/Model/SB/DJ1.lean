import Model.SB.DHist
namespace E2E.SB.J
open MM Fields Classical Skel Skel.Dist E2E E2E.RO E2E.SB E2E.SB.D
attribute [local irreducible] unifT
variable {K : Kem1} {σ : Type} {st : Step σ (KemQ K.toKem) (KemA K.toKem)}

def Le (d : Bool) (x y B : Rat) : Prop := if d then x ≤ y else y ≤ x + B
theorem Le.weak {d x y B B'} (h : Le d x y B) (hB : B ≤ B') : Le d x y B' := by
  cases d <;> simp only [Le, if_true, Bool.false_eq_true, if_false] at h ⊢ <;> grind
theorem Le.E {β : Type} {d B} (D : Dist β) {x y : β → Rat} (hB : 0 ≤ B) (h : ∀ b, D.Supp b → Le d (x b) (y b) B) :
    Le d (D.E x) (D.E y) B := by
  cases d <;> simp only [Le, if_true, Bool.false_eq_true, if_false] at h ⊢
  · exact E_le_add D hB h
  · exact E_mono_supp h
theorem Le.zero {d B} (hB : 0 ≤ B) : Le d 0 0 B := by
  cases d <;> simp only [Le, if_true, Bool.false_eq_true, if_false] <;> grind
theorem Le.abort {β : Type} {d B ε} (D : Dist β) (bad : β → Prop) [∀ b, Decidable (bad b)] {x y : β → Rat} (hB : 0 ≤ B)
    (h0 : ∀ b, 0 ≤ y b) (h1 : ∀ b, y b ≤ 1) (hε : d = false → P D bad ≤ ε) (h : ∀ b, ¬ bad b → Le d (x b) (y b) B) :
    Le d (D.E fun b => if bad b then 0 else x b) (D.E y) (B + ε) := by
  cases d <;> simp only [Le, if_true, Bool.false_eq_true, if_false] at h ⊢
  · have := abort_le D bad hB h1 fun b _ => h b; have := hε rfl; grind
  · exact E_mono _ fun b => by
      by_cases c : bad b
      · rw [if_pos c]; exact h0 b
      · rw [if_neg c]; exact h b c

def isV : KN K → Prop | .val _ => True | _ => False
def isK : KN K → Prop | .vk .. => True | _ => False
def Sh (kd : HK) (n : KN K) : Prop := if treeK kd then isTree n else if kd = .sk then isK n else isV n
noncomputable def cl (s : ISt K) : KN K → KN K
  | .vk th i w ids l => .val ((look s.opened (.vk th i w ids l)).getD [])
  | n => n
def tagV : Id × KN K → Bytes | (_, .val t) => t | _ => []
def VkOk (s : ISt K) : KN K → Prop
  | .vk th i w ids l => look s.opened (.vk th i w ids l) = some (sumOf ((ids.zip l).map tagV))
  | _ => True
structure R0 (s r : ISt K) (c : Nat) : Prop where
  τ : r.τ = s.τ
  ro : r.ro = s.ro
  priv : r.priv = s.priv
  encs : r.encs = s.encs
  made : r.made = s.made
  decd : r.decd = s.decd
  names : r.names = s.names.map (cl s)
  vk : ∀ n ∈ s.names, VkOk s n
  op : ∀ n, look s.opened n ≠ none → n ∈ s.names ∧ isK n
  ev : ∀ y x, look s.encs y = some x → isV x.2
  seen : s.seen.length ≤ c
variable {s r : ISt K} {c : Nat}
theorem R0.len (H : R0 s r c) : r.names.length = s.names.length := by rw [H.names, List.length_map]
theorem R0.name (H : R0 s r c) (a : Nat) : r.name a = cl s (s.name a) := by
  unfold ISt.name; rw [H.names, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s.names[a]? <;> rfl
theorem R0.up (H : R0 s r c) {c' : Nat} (h : c ≤ c') : R0 s r c' :=
  ⟨H.τ, H.ro, H.priv, H.encs, H.made, H.decd, H.names, H.vk, H.op, H.ev, Nat.le_trans H.seen h⟩
theorem cl_tree {n : KN K} (h : isTree n) : cl s n = n := by cases n <;> first | rfl | exact h.elim
theorem R0.val (H : R0 s r c) {a : Nat} {v : Bytes} (h : s.name a = .val v) : r.name a = .val v ∧ jval r a = v := by
  have := H.name a; rw [h] at this
  exact ⟨this, by unfold jval; rw [this]; rfl⟩
theorem R0.sk (H : R0 s r c) {a : Nat} (ha : a < s.names.length) (h : isK (s.name a)) : s.bytes (s.name a) = some (jval r a) := by
  have h1 := H.name a; have h2 := H.vk _ (name_mem ha)
  cases e : s.name a <;> rw [e] at h h1 h2 <;> first | exact h.elim | skip
  have hb : look s.opened _ = _ := h2
  show look s.opened _ = _
  unfold jval; rw [h1]; simp only [cl, hb]; rfl
theorem R0.push (H : R0 s r c) {n : KN K} (hn : VkOk s n) : R0 { s with names := s.names ++ [n] } { r with names := r.names ++ [cl s n] } c :=
  ⟨H.τ, H.ro, H.priv, H.encs, H.made, H.decd, by show _ = List.map (cl s) _; rw [H.names, List.map_append]; rfl,
   fun x hx => (List.mem_append.1 hx).elim (H.vk x) fun z => List.mem_singleton.1 z ▸ hn,
   fun x hx => ⟨List.mem_append_left _ (H.op x hx).1, (H.op x hx).2⟩, H.ev, H.seen⟩

theorem look_of_mem {X A : Type} [DecidableEq X] {l : Table X A} {e : X × A} (h : e ∈ l) : look l e.1 ≠ none := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨x1, x2⟩ := x
    rw [look_cons]; split
    · exact Option.some_ne_none _
    · rename_i c; exact ih ((List.mem_cons.1 h).resolve_left fun z => c (by rw [z]))
theorem R0.owner (H : R0 s r c) (v : Bytes) (x : KCall K) : s.owner v x = none := by
  unfold ISt.owner
  rw [List.find?_eq_none.2 fun e he => ?_]; rfl
  have := (H.op e.1 (look_of_mem he)).2
  obtain ⟨n, b⟩ := e
  cases n <;> first | exact this.elim | simp [KN.opens]
theorem call_eq {α : Type} (s : ISt K) (ho : ∀ v x, s.owner v x = none) (x : Call K) (f : ISt K → Big → KP K α) {b : Big}
    (h : look s.ro x = some b) : s.call x f = f s b := by
  unfold ISt.call; rw [h]
  cases x with
  | pub x => rfl
  | key v x => simp only [ho, Option.map_none]
def ab : Call K → Bool | .pub _ => true | .key _ (.rcpt ..) => true | _ => false
theorem V_call {α : Type} (s : ISt K) (ho : ∀ v x, s.owner v x = none) (x : Call K) (f : ISt K → Big → KP K α) (k : σ) (Ψ : α × σ → Rat) (h : look s.ro x = none) :
    V st (s.call x f) k Ψ = (unifT Big).E fun b => if ab x = true ∧ b.y ∈ s.seen then 0 else
      V st (f { s with ro := (x, b) :: s.ro, seen := if ab x then b.y :: s.seen else s.seen } b) k Ψ := by
  have A : ∀ (T : Big → KP K α), V st (.coin (unifT Big) fun b => if b.y ∈ s.seen then Prog.fail else T b) k Ψ =
      (unifT Big).E fun b => if True ∧ b.y ∈ s.seen then 0 else V st (T b) k Ψ := fun T => by
    rw [V_coin]; exact E_congr _ fun b => by
      by_cases c : b.y ∈ s.seen
      · rw [if_pos c, if_pos ⟨trivial, c⟩, V_fail]
      · rw [if_neg c, if_neg fun z => c z.2]
  unfold ISt.call; rw [h]
  cases x with
  | pub x => simp only [ab, if_true]; exact A _
  | key v x =>
    cases x <;> simp only [ho, Option.map_none, ab, if_true, Bool.false_eq_true, false_and, if_false, V_coin]
    rw [← V_coin]; exact A _

section call
variable {α β : Type} {d : Bool} {n : Nat} {k : σ} {ΨI : α × σ → Rat} {ΨJ : β × σ → Rat} {B : Rat}
theorem call_le (H : R0 s r c) (hc : d = false → c ≤ n) (hB : 0 ≤ B) (h0 : ∀ y, 0 ≤ ΨJ y) (h1 : ∀ y, ΨJ y ≤ 1) (x : Call K)
    (fI : ISt K → Big → KP K α) (fJ : ISt K → Big → KP K β)
    (IH : ∀ t sn b, look t x = some b → R0 { s with ro := t, seen := sn } { r with ro := t } (c + 1) →
      Le d (V st (fI { s with ro := t, seen := sn } b) k ΨI) (V st (fJ { r with ro := t } b) k ΨJ) B) :
    Le d (V st (s.call x fI) k ΨI) (V st (callJ r x fJ) k ΨJ) (B + n * ww) := by
  have z := cast_nn n ww_nn
  unfold callJ; rw [V_coin, H.ro]
  cases e : look s.ro x with
  | some b =>
    rw [E_lazy_some e]
    rw [call_eq s H.owner x fI e]
    exact (IH s.ro s.seen b e ⟨H.τ, rfl, H.priv, H.encs, H.made, H.decd, H.names, H.vk, H.op, H.ev, Nat.le_succ_of_le H.seen⟩).weak
      (by grind)
  | none =>
    rw [E_lazy_none e, ← unifT_big, V_call s H.owner x fI k ΨI e]
    refine Le.abort _ _ hB (fun _ => V_nn _ _ h0) (fun _ => V_le _ _ h1)
      (fun hd => Rat.le_trans (P_mono _ fun _ z => z.2) (seen_le _ (Nat.le_trans H.seen (hc hd)))) fun b _ => ?_
    refine IH _ _ b (by rw [look_cons, if_pos rfl]) ⟨H.τ, rfl, H.priv, H.encs, H.made, H.decd, H.names, fun m hm => ?_, H.op, H.ev, ?_⟩
    · have := H.vk m hm
      cases m <;> exact this
    · have := H.seen
      show (if ab x then b.y :: s.seen else s.seen).length ≤ c + 1
      split
      · exact Nat.succ_le_succ this
      · exact Nat.le_succ_of_le this

theorem comps_le (th : Y) (i : Id) (w : Wt) (nm : Nat → KN K) (h0 : ∀ y, 0 ≤ ΨJ y) (h1 : ∀ y, ΨJ y ≤ 1) (hB : 0 ≤ B) (l : List (Id × Nat)) :
    ∀ {s r : ISt K} {c : Nat}, R0 s r c → (d = false → c + l.length ≤ n) → (∀ x ∈ l, nm x.2 = .val (jval r x.2)) →
    ∀ (fI : ISt K → List (Id × KN K) → KP K α) (fJ : ISt K → List Bytes → KP K β),
    (∀ t sn (tg : List Bytes), R0 { s with ro := t, seen := sn } { r with ro := t } (c + l.length) →
      Le d (V st (fI { s with ro := t, seen := sn } (tg.map fun a => (0, .val a))) k ΨI) (V st (fJ { r with ro := t } tg) k ΨJ) B) →
    Le d (V st (ISt.comps th i w (l.map fun x => (x.1, nm x.2)) s fI) k ΨI) (V st (tagsJ th i w l r fJ) k ΨJ) (B + l.length * (n * ww)) := by
  have z := cast_nn n ww_nn
  induction l with
  | nil =>
    intro s r c H _ _ fI fJ IH
    have := IH s.ro s.seen [] ⟨H.τ, rfl, H.priv, H.encs, H.made, H.decd, H.names, H.vk, H.op, H.ev, H.seen⟩
    have e : ({ r with ro := s.ro } : ISt K) = r := by rw [← H.ro]
    rw [e] at this
    exact this.weak (by simp)
  | cons x l ih =>
    intro s r c H hc hv fI fJ IH
    simp only [List.map_cons, List.length_cons] at hc IH ⊢
    rw [hv x List.mem_cons_self]
    have z2 := cast_nn l.length z
    simp only [ISt.comps, tagsJ]
    refine Le.weak (call_le (n := n) (B := B + l.length * (n * ww)) H (fun e => by have := hc e; omega) (by grind) h0 h1 _ _ _
      fun t sn b _ H' => ?_) ?_
    · refine ih H' (fun e => by have := hc e; omega) (fun y hy => hv y (List.mem_cons_of_mem _ hy)) _ _ fun t' sn' tg H'' => ?_
      exact IH t' sn' (b.take 48 :: tg) (H''.up (by omega))
    · rw [Rat.natCast_add]; simp only [Rat.natCast_ofNat]; grind
end call

end E2E.SB.J
