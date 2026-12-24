import Refine.OwnKeys.Proof.RawStream
import Refine.OwnKeys.Proof.Game
import Refine.OwnKeysHash.Main
/-! # The game on the bytes of the hash is the game on seven functions -/
noncomputable section
namespace Refine.OwnKeys.Raw
open Aeneas Aeneas.Std Rust Classical Common Function
open OnBytes (Call State answer counted)
open scoped ENNReal
variable {N : ℕ}

/-! ## Values and their parts -/
theorem arr_spelt {n : Usize} (w : Array U8 n) {f : Fin n.val → Fin 256} (h : ∀ j, f j = spelt w j) : arr n f = w :=
  (congrArg _ (funext h)).trans ((arrays n).left_inv w)
theorem spelt_arr {n : Usize} (f : ℕ → Fin 256) {j : ℕ} (h : j < n.val) : spelt (arr n fun i => f i) j = f j := by
  simp [spelt, List.getD_eq_getElem?_getD, h]
theorem reply_parts (y : Ask N) (v : y.call.Reply) {o : Parts} (A : Agree y.shape o (y.parts v)) : y.reply o = v := by
  cases y with
  | announce | seed | release => exact arr_spelt _ fun j => A.1 j j.2
  | secret => exact A.2.1 0 Nat.one_pos
  | wrap => exact Prod.ext (A.2.1 0 Nat.one_pos) (arr_spelt _ fun j => A.1 j j.2)
  | mask =>
    refine Prod.ext (arr_spelt _ fun j => ?_) (arr_spelt _ fun j => ?_)
    · have : j.val < 32 := j.2
      exact (A.1 j (by show _ < 96; omega)).trans (if_pos this)
    · have : j.val < 64 := j.2
      exact (A.1 _ (by show _ < 96; omega)).trans ((if_neg (by omega)).trans (congrArg _ (by omega)))
  | expand =>
    refine Prod.ext (funext fun t => (A.2.1 t t.2).trans (dif_pos t.2)) (funext fun t => arr_spelt _ fun j => ?_)
    have : j.val < 32 := j.2
    have := t.2
    refine (A.2.2 _ (by show _ < 32 * N; omega)).trans ((dif_pos (by omega)).trans ?_)
    rw [show (32 * t.val + j.val) % 32 = j by omega]
    exact congrFun (congrArg (fun i => spelt (v.2 i)) (Fin.ext (show (32 * t.val + j.val) / 32 = t by omega))) _
theorem parts_reply (y : Ask N) (o : Parts) : Agree y.shape (y.parts (y.reply o)) o := by
  have no {P : ℕ → Prop} : ∀ j < 0, P j := fun _ h => absurd h (Nat.not_lt_zero _)
  cases y with
  | announce | seed | release => exact ⟨fun j h => spelt_arr _ h, no, no⟩
  | secret => exact ⟨no, fun t h => by rw [Nat.lt_one_iff.1 h]; rfl, no⟩
  | wrap => exact ⟨fun j h => spelt_arr _ h, fun t h => by rw [Nat.lt_one_iff.1 h]; rfl, no⟩
  | mask =>
    refine ⟨fun j h => ?_, no, no⟩
    have : j < 96 := h
    show (if _ then _ else _) = _
    split
    · exact spelt_arr (n := 32#usize) _ ‹_›
    · exact (spelt_arr (n := 64#usize) (fun i => o.1 (32 + i)) (show _ < 64 by omega)).trans (congrArg _ (by omega))
  | expand =>
    refine ⟨no, fun t h => dif_pos h, fun j h => ?_⟩
    have : j < 32 * N := h
    exact (dif_pos (by omega)).trans ((spelt_arr (n := 32#usize) (fun i => o.2.2 (32 * (j / 32) + i))
      (show _ < 32 by omega)).trans (congrArg _ (by omega)))

/-! ## Each string is the input of one hash at most -/
variable (hN : N ≤ 128) {cx : Long}
include hN
theorem number_val (j : Fin N) : (number j).val = j := Nat.mod_eq_of_lt (by have := j.2; show _ < 2 ^ 64; omega)
theorem number_iff {j j' : Fin N} : number j = number j' ↔ j = j' :=
  ⟨fun h => Fin.ext (by rw [← number_val hN, h, number_val hN]), fun h => h ▸ rfl⟩
theorem at_inj {y y' : Ask N} {x : Point} (h : At cx y x) (h' : At cx y' x) : y = y' := by
  have e := OwnKeysHash.hashes_separate.1 _ _ h.1 h'.1 (h.2.trans h'.2.symm)
  rcases y with ⟨_, _⟩ | ⟨_, _, _⟩ | _ | ⟨⟨_, _⟩, _⟩ | ⟨⟨⟨_, _⟩, _, _⟩, _, _, _⟩ | ⟨⟨_, _⟩, _, _⟩ | ⟨_, _, _⟩ <;>
  rcases y' with ⟨_, _⟩ | ⟨_, _, _⟩ | _ | ⟨⟨_, _⟩, _⟩ | ⟨⟨⟨_, _⟩, _, _⟩, _, _, _⟩ | ⟨⟨_, _⟩, _, _⟩ | ⟨_, _, _⟩ <;>
  simp only [Ask.input, reduceCtorEq, OwnKeysHash.Input.announce.injEq, OwnKeysHash.Input.seed.injEq,
    OwnKeysHash.Input.expand.injEq, OwnKeysHash.Input.mask.injEq, OwnKeysHash.Input.wrap.injEq,
    OwnKeysHash.Input.secret.injEq, OwnKeysHash.Input.release.injEq, number_iff hN, true_and] at e <;> simp only [e]
theorem inside_val {x : Point} {y : Ask N} (h : At cx y x) (v) (t : Cell cx N x) :
    stream (inside cx y v t).1 = y.shape.mend (y.parts v) (stream t.1) := by
  have e := stream_mend (o := y.parts v) (t.2 hN y h)
  rw [inside, dif_pos fun _ y' h' => ?_]
  · exact e
  · rw [at_inj hN h' h, Ends, e, mid_mend (lasts _ _)]
    exact t.2 hN y h
omit hN
theorem at_point {y : Ask N} {x x' : Point} (h : At cx y x) (h' : At cx y x') : x = x' := Subtype.ext (h.2.symm.trans h'.2)
theorem stream_inj : Injective stream := fun a b h => funext fun j => by simpa [stream] using congrFun h j

/-! ## A uniform oracle with its functions is uniform functions inside a uniform oracle -/
def fill (g : Draws N) (t : Oracle cx N) : Oracle cx N := fun x =>
  if h : ∃ y, At cx y x then inside cx h.choose (look g h.choose) (t x) else t x
theorem look_read (g : Draws N) (r : Oracle cx N) (y : Ask N) : look (read cx g r) y =
    if h : ∃ x, At cx y x then y.reply (y.shape.out (stream (r h.choose).1)) else look g y := by cases y <;> rfl
theorem look_at (g : Draws N) (r : Oracle cx N) {y : Ask N} {x} (h : At cx y x) :
    look (read cx g r) y = y.reply (y.shape.out (stream (r x).1)) := by
  have e : ∃ x, At cx y x := ⟨x, h⟩
  rw [look_read, dif_pos e, at_point e.choose_spec h]
theorem draws_ext {g g' : Draws N} (h : ∀ y, look g y = look g' y) (a : g.2.root = g'.2.root) (b : g.2.fresh = g'.2.fresh) :
    g = g' := by
  obtain ⟨⟨_, _, _, _, _⟩, _, _, _, _⟩ := g
  obtain ⟨⟨_, _, _, _, _⟩, _, _, _, _⟩ := g'
  simp only [Prod.mk.injEq, Seed.OwnKeys.Hashes.mk.injEq, OnBytes.Secrets.mk.injEq]
  exact ⟨⟨funext fun y => h (.announce y), funext fun y => h (.seed y), funext fun y => h (.expand y),
    funext fun y => h (.mask y), funext fun y => h (.wrap y)⟩, a, b, funext fun y => h (.secret y), funext fun y => h (.release y)⟩
include hN
theorem fill_at (g : Draws N) (t : Oracle cx N) {y : Ask N} {x} (h : At cx y x) :
    stream (fill g t x).1 = y.shape.mend (y.parts (look g y)) (stream (t x).1) := by
  have e : ∃ y, At cx y x := ⟨y, h⟩
  have s := e.choose_spec
  rw [fill, dif_pos e]
  generalize e.choose = y' at s
  obtain rfl := at_inj hN s h
  exact inside_val hN s ..
theorem read_fill (g : Draws N) (t : Oracle cx N) : read cx (read cx g t) (fill g t) = g := draws_ext (fun y => by
  by_cases e : ∃ x, At cx y x
  · obtain ⟨x, h⟩ := e
    rw [look_at _ _ h, fill_at hN g t h]
    exact reply_parts _ _ (out_mend (lasts _ _))
  · rw [look_read, dif_neg e, look_read, dif_neg e]) rfl rfl
theorem fill_fill (g : Draws N) (t : Oracle cx N) : fill (read cx g t) (fill g t) = t := funext fun x => by
  by_cases e : ∃ y : Ask N, At cx y x
  · obtain ⟨y, h⟩ := e
    refine Subtype.ext (stream_inj ?_)
    rw [fill_at hN _ _ h, fill_at hN _ _ h, look_at _ _ h]
    exact mend_mend (lasts _ _) (parts_reply ..)
  · exact (dif_neg e).trans (dif_neg e)
theorem swap (G : Draws N → Oracle cx N → ℝ≥0∞) :
    mean (unif (Draws N × Oracle cx N)) (fun d => G (read cx d.1 d.2) d.2) =
      mean (unif (Draws N)) fun g => mean (unif (Oracle cx N)) fun t => G g (fill g t) := by
  let φ : Draws N × Oracle cx N → Draws N × Oracle cx N := fun d => (read cx d.1 d.2, fill d.1 d.2)
  have inv : Involutive φ := fun d => Prod.ext (read_fill hN ..) (fill_fill hN ..)
  rw [← mean_unif_equiv inv.toPerm, ← mean_unif_prod fun d : Draws N × Oracle cx N => G d.1 (fill d.1 d.2)]
  simp only [Involutive.coe_toPerm, φ, read_fill hN]

/-! ## The relay -/
theorem relays (X : Draws N → own_key_timelock.Ext) (β : Bool) (g : Draws N) (t : Oracle cx N) {α : Type}
    (c : Prog (Call N ⊕ Point) (Reply cx N) α) (s : State N) :
    lawWith (fun u s => .pure (host hN cx X β g (fill g t) u s)) c s =
      lawWith (fun u s => .pure (@answer N hN cx (X g) β g.1 g.2 (u.step s) u, u.step s)) (c.via (relay cx t)) s := by
  induction c generalizing s with
  | ret a => rfl
  | draw l k ih => simp only [Prog.via, lawWith, ih]
  | ask u k ih =>
    rcases u with u | x
    · simp only [Prog.via, relay, call, Prog.bind, lawWith, PMF.pure_bind, ih]; rfl
    · have one (y : Ask N) : lawWith (fun u s => .pure (@answer N hN cx (X g) β g.1 g.2 (u.step s) u, u.step s))
          (((fun v => inside cx y v (t x)) <$> call y.call).bind fun r => (k r).via (relay cx t)) s =
          lawWith (fun u s => .pure (@answer N hN cx (X g) β g.1 g.2 (u.step s) u, u.step s))
            ((k (inside cx y (look g y) (t x))).via (relay cx t)) s := by cases y <;> exact PMF.pure_bind _ _
      rw [lawWith, PMF.pure_bind, ih, Prog.via]
      simp only [relay, host, fill]
      split
      exacts [(one _).symm, rfl]
theorem reads : Reads hN cx := by
  intro X 𝒜 β
  unfold guess OnBytes.guess Seed.chance
  refine congrArg _ ((swap hN fun g r => ((lawWith (fun u s => .pure (host hN cx (fun g => X g.1 g.2) β g r u s)) 𝒜 {}).map
    fun r => r.1 = true) True).trans (mean_congr _ fun g _ => ?_))
  simp only [relays]
  show _ = (PMF.map _ (PMF.bind _ _)) True
  rw [PMF.map_bind]; rfl
omit hN
theorem calls_via (t : Oracle cx N) {α : Type} : ∀ (c : Prog (Call N ⊕ Point) (Reply cx N) α) (q : ℕ),
    c.Calls (Sum.elim counted fun _ => true) q → (c.via (relay cx t)).Calls counted q
  | .ret _, _, _ => trivial
  | .draw _ f, q, h => fun b => calls_via t (f b) q (h b)
  | .ask (.inl u) f, _, h => ⟨h.1, fun r => calls_via t (f r) _ (h.2 r)⟩
  | .ask (.inr x) f, q, h => by
    simp only [Prog.via, relay]
    split
    · rename_i e
      generalize e.choose = y
      cases y <;> exact ⟨h.1, fun r => calls_via t (f _) _ (h.2 _)⟩
    · exact OnBytes.calls_mono _ _ (calls_via t (f _) _ (h.2 _)) (Nat.sub_le ..)
theorem calls_plain (𝒜 : Adversary cx N) (q : ℕ) (h : 𝒜.Calls (Sum.elim counted fun _ => true) q) :
    (plain cx 𝒜).Calls counted q := fun t => calls_via t 𝒜 q h
end Refine.OwnKeys.Raw
