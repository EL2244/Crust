import Refine.Ogive.Statement.Views
import Refine.Ogive.Proof.Apart
/-! # The public inputs of the framed hash in key generation -/
namespace Refine.Ogive.Apart
open Classical Common
open Rust (le)
open Rime.Encoding (frame)
open Refine.Mldsa (read)

theorem views : Views := fun φ => by
  refine ⟨fun _ => isK, fun _ _ _ => ⟨_, isK, isK⟩, fun _ _ _ => isK, fun _ _ _ _ => ⟨_, isF, rfl⟩, fun _ _ _ _ _ => ⟨_, isF, rfl⟩,
    fun t => ⟨fun _ _ => isF, fun _ _ _ => isF, fun _ _ => ⟨_, isK, isK⟩, fun l t' h => ?_⟩, fun _ _ _ _ => isK, fun u u' m h => ?_, fun u u' m h => ?_, fun u m h => ?_⟩
  · obtain ⟨_, -, h⟩ := bind_ok h
    cases h
    refine ⟨_, _, rfl, rfl, isK, fun e => ?_⟩
    simp only [if_pos e, List.take_append_drop]; exact isF
  · obtain ⟨σ, e, h⟩ := bind_ok h
    cases h; exact ⟨σ, e, rfl⟩
  · obtain ⟨y, e, h⟩ := bind_ok h
    cases h; exact ⟨rfl, rfl, _, y, e, rfl⟩
  · obtain ⟨g, e, h⟩ := bind_ok h
    iterate 2 obtain ⟨_, -, e⟩ := bind_ok e
    cases e
    iterate 2 obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨σ, e, h⟩ := bind_ok h
    cases h; exact ⟨σ, e, rfl⟩

/-! The steps below use the claims, not the text under them. -/
theorem headK {tag} (h : tag ∈ keygenTags) : "rime/keygen/" ++ tag ∈ heads := List.mem_append_left _ (List.mem_map_of_mem h)
theorem headF {F : Form} {tag} (h : tag ∈ formTags) : F.head ++ tag ∈ heads :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨F, by cases F <;> simp, List.mem_map_of_mem h⟩)
theorem first_byte {f g : Stream} {n m} (hn : 0 < n) (hm : 0 < m) (e : read f 0 n = read g 0 m) : f 0 = g 0 := by
  have := congrArg (·[0]?) e
  simpa [Mldsa.read, hn, hm] using this
theorem read_length (f : Stream) (n) : (read f 0 n).length = n := by simp [Mldsa.read]
/-- A hash that tells one input from all others. -/
theorem tell {x x' : Bytes} {n m} (hn : 0 < n) (hm : 0 < m) (e : ∀ h : Bytes → Stream, read (h x) 0 n = read (h x') 0 m) : x = x' := by
  by_contra c
  simpa [Ne.symm c] using first_byte hn hm (e fun y _ => if y = x then 1 else 0)
/-- The same for a hash inside a hash. -/
theorem tell₂ {i i' : Bytes} {o o' : Bytes → Bytes} {n m} (hn : 0 < n) (hm : 0 < m) (d : ∀ y : Bytes, y.length = 64 → o y ≠ i)
    (e : ∀ h : Bytes → Stream, read (h (o (read (h i) 0 64))) 0 n = read (h (o' (read (h i') 0 64))) 0 m) :
    ∃ y y' : Bytes, y.length = 64 ∧ y'.length = 64 ∧ o y = o' y' ∧ (y = y' → i = i') := by
  let one : Bytes := read (fun _ => 1) 0 64
  let h : Bytes → Stream := fun y _ => if y = i then 1 else if y = o one then 2 else 0
  have a : h i = fun _ => 1 := by funext; simp [h]
  have b := first_byte hn hm (e h)
  rw [a] at b
  have c : h (o one) 0 = 2 := by simp [h, d one (read_length _ _)]
  refine ⟨one, read (h i') 0 64, read_length _ _, read_length _ _, ?_, fun k => ?_⟩
  · by_contra k
    rw [show h (o (read (fun _ => 1) 0 64)) 0 = 2 from c] at b
    simp only [h, if_neg (Ne.symm k)] at b
    split_ifs at b <;> exact absurd b (by decide)
  · by_contra z
    have := first_byte (by norm_num) (by norm_num) k
    simp only [h, if_neg (Ne.symm z)] at this
    split_ifs at this <;> exact absurd this (by decide)
theorem varies {φ : Fns} {g : Fns → Bytes} {n} (hn : 0 < n) (e : ∀ c : Fin 256, g { φ with h := fun _ _ => c } = read (fun _ => c) 0 n) : Varies φ g :=
  ⟨fun _ _ => 0, fun _ _ => 1, fun k => absurd (first_byte hn hn ((e 0).symm.trans (k.trans (e 1)))) (by decide)⟩
theorem moved {φ : Fns} {g : Fns → Bytes} {x : Bytes} (hx : x ≠ []) (e : ∀ c : Fin 256, g { φ with h := fun _ _ => c } = xor (read (fun _ => c) 0 x.length) x) : Varies φ g := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hx
  refine ⟨fun _ _ => 0, fun _ _ => 1, fun k => ?_⟩
  have k := (e 0).symm.trans (k.trans (e 1))
  simp only [Ogive.xor, Mldsa.read, List.length_cons, List.ofFn_succ, List.zipWith_cons_cons] at k
  exact (by decide +kernel : ∀ a : Fin 256, Fin.ofNat 256 ((0 : Fin 256).val ^^^ a.val) ≠ Fin.ofNat 256 ((1 : Fin 256).val ^^^ a.val)) a (List.cons.inj k).1
/-- An outer input with the digest of an inner one among its parts. -/
theorem nested {s s' u u' : String} {a a' b b' : List Bytes} {e e' : Bytes} {n m} (hs : s ∈ heads) (hs' : s' ∈ heads) (hu : u ∈ heads) (hu' : u' ∈ heads) (d : s ≠ u)
    (hn : 0 < n) (hm : 0 < m) (len : a.length = a'.length) (k : ∀ x ∈ (a ++ e :: b) ++ (a' ++ e' :: b'), x.length < 2 ^ 64)
    (q : ∀ h : Bytes → Stream, read (h (frame s (a ++ read (h (frame u [e])) 0 64 :: b))) 0 n = read (h (frame s' (a' ++ read (h (frame u' [e'])) 0 64 :: b'))) 0 m) :
    a ++ e :: b = a' ++ e' :: b' := by
  simp only [List.mem_append, List.mem_cons] at k
  obtain ⟨y, y', hy, hy', o, i⟩ := tell₂ (o := fun y => frame s (a ++ y :: b)) (o' := fun y => frame s' (a' ++ y :: b')) hn hm
    (fun y hy c => d (framed.2.2 s hs u hu _ _ (by simp only [List.mem_append, List.mem_cons]; grind) c).1) q
  obtain ⟨rfl, c⟩ := List.append_inj (framed.2.2 s hs s' hs' _ _ (by simp only [List.mem_append, List.mem_cons]; grind) o).2 len
  obtain ⟨c, d'⟩ := List.cons.inj c
  have := (framed.2.2 u hu u' hu' _ _ (by simp only [List.mem_append, List.mem_cons]; grind) (i c)).2
  rw [(List.cons.inj this).1, d']
theorem differ {F : Form} : F.head ++ "dkg/coin" ≠ "rime/keygen/" ++ "description" ∧ F.head ++ "dkg/deal" ≠ "rime/keygen/" ++ "description" := by
  cases F <;> decide +kernel
theorem binds : Binds := fun φ => by
  have K {tag} (h : tag ∈ keygenTags := by decide +kernel) := headK h
  have H {F : Form} {tag} (h : tag ∈ formTags := by decide +kernel) := headF (F := F) h
  have V (c : Fin 256) := views { φ with h := fun _ _ => c }
  refine ⟨fun t t' j j' e e' => ⟨varies (n := 64) (by norm_num) fun c => ?_, fun k q => ?_⟩, fun a a' b b' c c' => ⟨varies (n := 64) (by norm_num) fun z => ?_, fun k q => ?_⟩,
    fun t t' j j' c c' => ⟨varies (by split_ifs <;> norm_num) fun z => (((V z).2.2.2.2.2.1 t).1 j c).1, fun k q => ?_⟩,
    fun t t' i i' l l' x x' => ⟨varies (by norm_num) fun z => (((V z).2.2.2.2.2.1 t).2.1 i l x).1, fun k q => ?_⟩,
    fun r r' s s' n n' i i' x x' y y' => ⟨varies (by norm_num) fun z => ((pools _).2.2.1 r s n i x y).2.1.1, fun k q => ?_⟩,
    fun x hx => ⟨fun ps => moved hx fun c => ?_, fun seed gid i => moved hx fun c => ?_, fun r side round sender => moved hx fun c => ?_⟩⟩
  · obtain ⟨_, -, v, -⟩ := ((V c).2.2.2.2.2.1 t).2.2.1 j e
    exact v
  · refine nested (a := [_, _, _]) (a' := [_, _, _]) (b := []) (b' := []) (K (tag := "round")) (K (tag := "round")) (K (tag := "entry")) (K (tag := "entry"))
      (by decide +kernel) (n := 64) (m := 64) (by norm_num) (by norm_num) rfl k fun h => ?_
    obtain ⟨_, ⟨rfl, -⟩, v, -⟩ := ((views { φ with h := h }).2.2.2.2.2.1 t).2.2.1 j e
    obtain ⟨_, ⟨rfl, -⟩, v', -⟩ := ((views { φ with h := h }).2.2.2.2.2.1 t').2.2.1 j' e'
    exact v.symm.trans ((q h).trans v')
  · obtain ⟨_, -, v, -⟩ := (V z).2.1 a b c
    exact v
  · refine nested (a := [_, _]) (a' := [_, _]) (b := []) (b' := []) (K (tag := "group")) (K (tag := "group")) (K (tag := "public")) (K (tag := "public"))
      (by decide +kernel) (n := 64) (m := 64) (by norm_num) (by norm_num) rfl k fun h => ?_
    obtain ⟨_, ⟨rfl, -⟩, v, -⟩ := (views { φ with h := h }).2.1 a b c
    obtain ⟨_, ⟨rfl, -⟩, v', -⟩ := (views { φ with h := h }).2.1 a' b' c'
    exact v.symm.trans ((q h).trans v')
  · refine nested (a := []) (a' := []) (H (F := t.d.τ.form) (tag := "dkg/coin")) (H (F := t'.d.τ.form) (tag := "dkg/coin")) (K (tag := "description")) (K (tag := "description"))
      differ.1 (n := if t.d.τ.form = .three then 96 else 64) (m := if t'.d.τ.form = .three then 96 else 64) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) rfl k fun h => ?_
    have v := (((views { φ with h := h }).2.2.2.2.2.1 t).1 j c).1
    have v' := (((views { φ with h := h }).2.2.2.2.2.1 t').1 j' c').1
    rw [((views { φ with h := h }).1 t.d).1] at v
    rw [((views { φ with h := h }).1 t'.d).1] at v'
    exact v.symm.trans ((q h).trans v')
  · refine nested (a := []) (a' := []) (H (F := t.d.τ.form) (tag := "dkg/deal")) (H (F := t'.d.τ.form) (tag := "dkg/deal")) (K (tag := "description")) (K (tag := "description"))
      differ.2 (n := 64) (m := 64) (by norm_num) (by norm_num) rfl k fun h => ?_
    have v := (((views { φ with h := h }).2.2.2.2.2.1 t).2.1 i l x).1
    have v' := (((views { φ with h := h }).2.2.2.2.2.1 t').2.1 i' l' x').1
    rw [((views { φ with h := h }).1 t.d).1] at v
    rw [((views { φ with h := h }).1 t'.d).1] at v'
    exact v.symm.trans ((q h).trans v')
  · refine (framed.2.2 _ (H (F := r.links[s]!.form) (tag := "pool/mac")) _ (H (F := r'.links[s']!.form) (tag := "pool/mac")) _ _ k
      (tell (n := 32) (m := 32) (by norm_num) (by norm_num) fun h => ?_)).2
    exact ((pools { φ with h := h }).2.2.1 r s n i x y).2.1.1.symm.trans ((q h).trans ((pools { φ with h := h }).2.2.1 r' s' n' i' x' y').2.1.1)
  · obtain ⟨_, ⟨rfl, -⟩, v⟩ := ((keys { φ with h := fun _ _ => c }).2.2.1 ps x).1
    exact v
  · obtain ⟨_, _, -, ⟨rfl, -⟩, v⟩ := (keys { φ with h := fun _ _ => c }).2.2.2.2.1 seed gid i x
    show List.take _ (closeBox _ seed gid i x) = _
    rw [v, List.take_left' (by simp [Ogive.xor, Mldsa.read])]
  · obtain ⟨_, ⟨rfl, -⟩, v⟩ := ((pools { φ with h := fun _ _ => c }).2.2.1 r side round sender x []).1
    exact v
end Refine.Ogive.Apart
