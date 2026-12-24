import Proof.Api.Row
import NistP.Edge.Lists
import NistP.Edge.Sim
/-! # Rules of `Ev` for the operations of `api.c` and `sha3.c` -/
namespace PQ.Api
open NistP.Edge PQ.Top

variable {A : Program} {X : Outside} {Λ : Leak} {v v1 v2 : Array Val} {m m1 m2 : Mem} {l l1 l2 : List Event}

theorem traced {t e l'} (h : Ev A X Λ t v m e v1 m1 l) (k : l = l') : Ev A X Λ t v m e v1 m1 l' := k ▸ h

theorem ev_num {n} : Ev A X Λ (.code (.num n)) v m (.ok [.int n]) v m [] := .op (a := []) (e := .ok _) (l2 := []) rfl .nil rfl
theorem ev_unset : Ev A X Λ (.code .unset) v m (.ok [.unset]) v m [] := .op (a := []) (e := .ok _) (l2 := []) rfl .nil rfl

theorem ev_get {x a} (h : v[x]? = some a) (k : a ≠ .unset) : Ev A X Λ (.code (.get x)) v m (.ok [a]) v m [] :=
  .op (a := []) (e := .ok _) (l2 := []) rfl .nil (by simp [action, act, h, k, Option.filter])

theorem ev_one {c a x e} (o : operands c = some [a]) (h : Ev A X Λ (.code a) v m (.ok [x]) v1 m1 l1)
    (k : action c [x] ⟨v1, m1, []⟩ = some (e, ⟨v2, m2, l2⟩)) : Ev A X Λ (.code c) v m (e.map ([·])) v2 m2 (l2 ++ l1) :=
  .op o (.cons h .nil) k

theorem ev_two {c a b x y e} (o : operands c = some [a, b]) (h : Ev A X Λ (.code a) v m (.ok [x]) v m l1)
    (h' : Ev A X Λ (.code b) v m (.ok [y]) v m l) (k : action c [x, y] ⟨v, m, []⟩ = some (e, ⟨v2, m2, l2⟩)) :
    Ev A X Λ (.code c) v m (e.map ([·])) v2 m2 (l2 ++ (l ++ l1)) :=
  .op o (.cons h (.cons h' .nil)) k

theorem ev_three {c a b d x y z e} (o : operands c = some [a, b, d]) (h : Ev A X Λ (.code a) v m (.ok [x]) v m [])
    (h' : Ev A X Λ (.code b) v m (.ok [y]) v m []) (h'' : Ev A X Λ (.code d) v m (.ok [z]) v m [])
    (k : action c [x, y, z] ⟨v, m, []⟩ = some (e, ⟨v2, m2, l2⟩)) : Ev A X Λ (.code c) v m (e.map ([·])) v2 m2 l2 :=
  traced (.op o (.cons h (.cons h' (.cons h'' .nil))) k) (by simp)

theorem ev_set {x a w} (h : Ev A X Λ (.code a) v m (.ok [w]) v1 m1 l) (k : x < v1.size) :
    Ev A X Λ (.code (.set x a)) v m (.ok [w]) (v1.setIfInBounds x w) m1 l :=
  ev_one (e := .ok w) (l2 := []) rfl h (by simp [action, bind_run, assign, act, k]; rfl)

theorem ev_ret {a w} (h : Ev A X Λ (.code a) v m (.ok [w]) v1 m1 l) : Ev A X Λ (.code (.ret a)) v m (.error (.ret w)) v1 m1 l :=
  ev_one (e := .error (.ret w)) (l2 := []) rfl h rfl

theorem ev_bin {o t a b i j r} (h : Ev A X Λ (.code a) v m (.ok [.int i]) v m l1) (h' : Ev A X Λ (.code b) v m (.ok [.int j]) v m l)
    (k : o.eval t i j = some r) : Ev A X Λ (.code (.bin o t a b)) v m (.ok [.int r]) v m ((o.shows i j r).reverse ++ (l ++ l1)) :=
  ev_two (e := .ok (.int r)) rfl h h' (by simp [action, k, bind_run, must, act, see, -bind_pure_comp, pure_run])

theorem ev_step {a} {p : Ptr} {k} (h : Ev A X Λ (.code a) v m (.ok [.ptr p]) v m []) (lo : p.lo ≤ p.off) (hi : p.off + k ≤ p.hi) (s : k < 2 ^ 64) :
    Ev A X Λ (.code (.step 1 u64 a (.num k))) v m (.ok [.ptr (plus p k)]) v m [] :=
  ev_two (e := .ok (.ptr (plus p k))) (l2 := []) rfl h ev_num (by
    have : (p.lo : Int) ≤ p.off + k ∧ (p.off : Int) + k ≤ p.hi := by omega
    simp only [action, Ty.val, u64, Bool.false_eq_true, false_and, ite_false, Int.one_mul, this, and_self, ite_true]; rfl)

theorem ev_load {a} {p : Ptr} {n w} (h : Ev A X Λ (.code a) v m (.ok [.ptr p]) v m []) (ok : m.ok p n n = true) (k : decode (m.read p n) = some w) :
    Ev A X Λ (.code (.load n a)) v m (.ok [w]) v m [.touch p.blk p.off n] :=
  ev_one (e := .ok w) (l2 := [_]) rfl h (by simp [action, fetch, need, look, ok, k, bind_run, must, act, see])

theorem ev_store {a b} {p : Ptr} {n x} (h : Ev A X Λ (.code a) v m (.ok [.ptr p]) v m []) (h' : Ev A X Λ (.code b) v m (.ok [.int x]) v m l)
    (ok : m.room p n n = true) :
    Ev A X Λ (.code (.store n a b)) v m (.ok [.int x]) v (m.write p (bytes (le n x))) (.touch p.blk p.off n :: l) :=
  traced (ev_two (e := .ok (.int x)) (l2 := [.touch p.blk p.off n]) rfl h h' (by
    have := before_bytes (p.blk + 1) (le n x)
    simp only [Before, List.all_eq_true] at this
    simp [action, put, need, change, encode_int, ok, eq_true this, bind_run, must, act, see]; rfl)) (by simp)

theorem ev_fill {a b} {p : Ptr} {n} (h : Ev A X Λ (.code a) v m (.ok [.ptr p]) v m []) (h' : Ev A X Λ (.code b) v m (.ok [.int n]) v m [])
    (ok : m.room p n 1 = true) :
    Ev A X Λ (.code (.fill a (.num 0) b)) v m (.ok [.ptr p]) v (m.write p (.replicate n (.byte 0))) [.touch p.blk p.off n] :=
  ev_three (e := .ok (.ptr p)) rfl h ev_num h' (by simp [action, put, need, change, ok, bind_run, act, see, Cell.before]; rfl)

theorem ev_copy {a b} {p q : Ptr} {n c} (h : Ev A X Λ (.code a) v m (.ok [.ptr p]) v m []) (h' : Ev A X Λ (.code b) v m (.ok [.ptr q]) v m [])
    (ne : p.blk ≠ q.blk) (ok : m.room p n 1 = true) (ok' : m.ok q n 1 = true) (k : m.read q n = bytes c) :
    Ev A X Λ (.code (.copy false a b (.num n))) v m (.ok [.ptr p]) v (m.write p (bytes c)) [.touch p.blk p.off n, .touch q.blk q.off n] :=
  ev_three (e := .ok (.ptr p)) rfl h h' ev_num (by
    have := before_bytes (p.blk + 1) c
    have len : (bytes c).length = n := by rw [← k]; simp
    simp only [Before, List.all_eq_true] at this
    simp [action, put, fetch, look, need, change, ok, ok', k, eq_true this, len, Ptr.apart, ne, bind_run, act, see]; rfl)

theorem ev_call {f cs xs e v3 m3 l3} (h : Ev A X Λ (.list cs) v m (.ok xs) v2 m2 l2) (k : .unset ∉ xs)
    (c : Ev A X Λ (.call f xs) v2 m2 e v3 m3 l3) : Ev A X Λ (.code (calling f cs)) v m e v3 m3 (l3 ++ l2) := by
  have a : ∀ l : List Code, closed (l.foldr .arg .nil) = true ∧ arguments (l.foldr .arg .nil) = l := fun l => by
    induction l with
    | nil => exact ⟨rfl, rfl⟩
    | cons _ _ ih => exact ⟨ih.1, congrArg _ ih.2⟩
  exact traced (.call (.op (a := []) (e := .ok _) (l2 := []) rfl .nil rfl) (a cs).1 ((a cs).2.symm ▸ h) k c) (by simp)

theorem ev_cons {a r x xs} (h : Ev A X Λ (.code a) v m (.ok [x]) v m []) (k : Ev A X Λ (.list r) v m (.ok xs) v m []) :
    Ev A X Λ (.list (a :: r)) v m (.ok (x :: xs)) v m [] := .cons h k

theorem ev_masked {x c k} (h : v[x]? = some (.int c)) : Ev A X Λ (.code (masked x k)) v m (.ok [.int (c &&& k)]) v m [] :=
  ev_bin (ev_get h nofun) ev_num rfl

theorem ev_eq {a i j} (h : Ev A X Λ (.code a) v m (.ok [.int i]) v m []) :
    Ev A X Λ (.code (.bin .eq u32 a (.num j))) v m (.ok [.int (i == j).toNat]) v m [.word (i == j).toNat] := ev_bin h ev_num rfl

theorem ev_ite {c a b n e} (h : Ev A X Λ (.code c) v m (.ok [.int n]) v1 m1 l1) (k : Ev A X Λ (.code (if n != 0 then a else b)) v1 m1 e v2 m2 l2) :
    Ev A X Λ (.code (.ite c a b)) v m e v2 m2 (l2 ++ .turn (n != 0) :: l1) := .ite h rfl k

end PQ.Api
