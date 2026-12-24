import Gyre.Unfiltered.Witness.Strong3
import Gyre.Unfiltered.Witness.Strong4
import Gyre.Unfiltered.Witness.StrongBase
open Gyre.Unfiltered.Witness Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.StrongWitness
open Classical Gyre.Unfiltered.Witness

variable {h : Bytes → Out} {A : Mat} {t : Vec 6 Fq} {s1 : Vec 5 Fq} {rho : Fin 32 → Fin 256} {m mu tr : Bytes}
  {edit : Forgery → Forgery} {r : Ready Fq} {s : St} {made : List Forgery} {b : Forgery × St × List Forgery}

def output (m : Bytes) (edit : Forgery → Forgery) (rho : Fin 32 → Fin 256) (A : Mat) (t : Vec 6 Fq)
    (d e psi lam : List Fq) : Coin.Prog Call Call.Reply Forgery :=
  Coin.call (Call.hash (pkEncode rho t)) >>= fun tr : Out => Coin.call (Call.hash (take 64 tr ++ m)) >>= fun o₀ : Out =>
    Coin.call (Call.hash (take 64 o₀ ++ w1Encode (w1From (d.getD · 0) e))) >>= fun o : Out =>
      Coin.call (Call.hash (take 48 o)) >>= fun o' : Out => pure (if lam = [] then large else
        edit (signature (fun x => if x.length = 48 then o' else o) A t (d.getD · 0) m (take 64 o₀) e psi lam))
def rest (m : Bytes) (edit : Forgery → Forgery) (rho : Fin 32 → Fin 256) (A : Mat) (t : Vec 6 Fq) (d : List Fq) :
    Coin.Prog Call Call.Reply Forgery :=
  Coin.call (Call.message 0 m) >>= fun e => Coin.call (Call.step 0) >>= fun psi => Coin.call (Call.step 0) >>= fun _ =>
    Coin.call (Call.step 0) >>= fun lam => output m edit rho A t d e psi lam
theorem copier_eq (v : List (List Fq)) : copier m edit rho A t v = watch (rest m edit rho A t) := rfl

theorem output_all {fin : Finisher} {d e psi lam : List Fq} (hs : s.set = fun _ => none)
    (u : Under h ((output m edit rho A t d e psi lam).serve (respondListing A t tr fin) (s, made)) b) :
    b = (if lam = [] then large else
      edit (signature h A t (d.getD · 0) m (take 64 (h (take 64 (h (pkEncode rho t)) ++ m))) e psi lam), s, made) := by
  rw [output, serve_hash hs] at u
  replace u := under_call u
  rw [serve_hash hs] at u
  replace u := under_call u
  rw [serve_hash hs] at u
  replace u := under_call u
  rw [serve_hash hs] at u
  replace u := under_call u
  rw [pure_def, serve_ret, signature_two] at u
  exact leaf_pure.1 u.leaf

def answer (h : Bytes → Out) (r : Ready Fq) (mu : Bytes) : Out :=
  h (take 48 (h (mu ++ w1Encode (w1From r.d (eOf r)))))
def opened (h : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (r : Ready Fq) (mu : Bytes) : List Fq :=
  lamOf r (psiOf s1 r (answer h r mu)) (psiOf' A t s1 r (answer h r mu))
def triple (h : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (r : Ready Fq) (m mu : Bytes) : Forgery :=
  signature h A t r.d m mu (eOf r) (List.ofFn (psiOf s1 r (answer h r mu))) (opened h A t s1 r mu)

attribute [local irreducible] eOf lamOf psiOf psiOf'

theorem under_gives {l : List Forgery} (u : Under h (gives Coin.call A t r.d m mu (finish A t s1 r mu)) l) :
    l = if opened h A t s1 r mu = [] then [] else [triple h A t s1 r m mu] := by
  rw [gives_eq, ahead_finish, bind_assoc] at u
  replace u := under_call u
  rw [bind_assoc] at u
  replace u : Under h (if opened h A t s1 r mu = [] then _ else _) l := under_call u
  split_ifs at u ⊢
  · exact under_pure u
  · replace u := under_call u
    replace u := under_call u
    dsimp only at u
    rw [signature_two] at u
    exact under_pure u

theorem rest_ready (hr : s.attempts 0 = .ret (some r)) (hs : s.set = fun _ => none)
    (htr : tr = take 64 (h (pkEncode rho t))) (hmu : mu = take 64 (h (tr ++ m)))
    (u : Under h ((rest m edit rho A t (List.ofFn r.d)).serve (respondListing A t tr (realFin A t s1)) (s, made)) b) :
    b.2.1.set = (fun _ => none) ∧ m ∈ b.2.1.msgs ∧ (opened h A t s1 r mu = [] ∧ b.1 = large ∨
      opened h A t s1 r mu ≠ [] ∧ b.1 = edit (triple h A t s1 r m mu) ∧ b.2.2 = triple h A t s1 r m mu :: made) := by
  rw [rest, call_bind, serve_ask, listing_ready _ hr, Unfiltered.Witness.hash_eq hs, bind_assoc] at u
  replace u := under_call u
  rw [← hmu, realFin, pure_bind, bind_assoc, Unfiltered.Witness.hash_eq hs] at u
  obtain ⟨l, ul, u⟩ := under_bind u
  rw [St.step] at u
  dsimp only at u
  rw [Function.update_self, next_finish, map_pure, pure_bind, pure_bind, serve_step (by exact hs)] at u
  dsimp only at u
  rw [Function.update_self, next_first, bind_assoc] at u
  replace u := under_call u
  rw [bind_assoc] at u
  replace u := under_call u
  rw [pure_bind, serve_step (by exact hs), moved_tries, next_second, pure_bind, serve_step (by exact hs), moved_tries,
    next_third, pure_bind] at u
  dsimp only at u
  have d : (fun k : Fin (6 * 256) => (List.ofFn r.d).getD k 0) = r.d := by
    funext k; rw [Signs.getD_ofFn, nth, dif_pos k.2]
  rw [output_all (by exact hs) u, d, ← htr, ← hmu, under_gives ul]
  refine ⟨hs, List.mem_cons_self, ?_⟩
  by_cases e : opened h A t s1 r mu = []
  · exact .inl ⟨e, if_pos e⟩
  · exact .inr ⟨e, if_neg e, by rw [if_neg e]; rfl⟩

theorem rest_void {fin : Finisher} {d : List Fq} (hr : s.attempts 0 = .ret none) (hs : s.set = fun _ => none)
    (u : Under h ((rest m edit rho A t d).serve (respondListing A t tr fin) (s, made)) b) : b.1 = large := by
  have still : next Coin.call (.ret none : Attempt) = pure ([], .ret none) := rfl
  rw [rest, call_bind, serve_ask, listing_unready _ (by rw [hr]; rintro ⟨_, e⟩; cases e), pure_bind, serve_step hs, hr,
    still, pure_bind, serve_step (by exact hs), moved_tries, still, pure_bind, serve_step (by exact hs), moved_tries,
    still, pure_bind] at u
  rw [output_all (by exact hs) u]
  dsimp only
  exact if_pos rfl

theorem copier_all {v : List (List Fq)} (u : Under h ((copier m edit rho A t v).serve
    (respondListing A t (take 64 (h (pkEncode rho t))) (realFin A t s1)) (St.init A, [])) b) :
    b.1 = large ∨ ∃ g, b.1 = edit g ∧ b.2.2 = [g] ∧ g.msg ∈ b.2.1.msgs := by
  rw [copier_eq] at u
  obtain ⟨s, d, hr | ⟨r, hr, hd⟩, hs, u⟩ := watch_all u
  · exact .inl (rest_void hr hs u)
  rw [hd] at u
  obtain ⟨_, hm, ⟨_, e⟩ | ⟨_, e, e'⟩⟩ := rest_ready hr hs rfl rfl u
  · exact .inl e
  · exact .inr ⟨_, e, e', hm⟩

theorem signature_short (H : Bytes → Out) {d : Vec 6 Fq} {psi : Vec 5 Fq} {psi' : Vec 6 Fq} (ok : accepts d psi psi')
    (e lam : List Fq) : infNorm (signature H A t d m mu e (List.ofFn psi) lam).z ≤ 523596 := by
  refine Signs.norm_of_int fun i => ?_
  obtain ⟨lo, hi⟩ := ok.1 i
  unfold q at hi
  refine ⟨((psi i).val / 8 : ℕ) - 523776 - (((lam.getD (i / 4) 0).val / 32 ^ (i % 4 : ℕ) % 32 : ℕ) - 16),
    by omega, by omega, ?_⟩
  rw [Int.cast_sub, Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  unfold signature
  dsimp only
  rw [Signs.getD_ofFn, nth, dif_pos i.2]
  rfl

theorem signature_ct (o : Out) (d : Vec 6 Fq) (e psi lam : List Fq) :
    (signature (fun _ => o) A t d m mu e psi lam).ct = take 48 o := by simp only [signature]

theorem copier_path (v : List (List Fq)) : ∃ g s, Under (fun _ _ => 0) ((copier m edit rho 0 0 v).serve
    (respondListing 0 0 (take 64 fun _ => 0) (realFin 0 0 0)) (St.init 0, [])) (edit g, s, [g]) ∧
    s.set = (fun _ => none) ∧ g.msg ∈ s.msgs ∧ infNorm g.z ≤ 523596 ∧ g.ct = take 48 fun _ => 0 := by
  obtain ⟨s, r, hr, ok, hs, w⟩ := watch_path (α := Forgery) (h := fun _ _ => 0) (A := 0) (t := 0)
    (tr := take 64 fun _ => 0) (fin := realFin 0 0 0) (made := [])
  obtain ⟨⟨f, s', l⟩, u⟩ := Under.total (fun _ _ => 0) ((rest m edit rho 0 0 (List.ofFn r.d)).serve
    (respondListing 0 0 (take 64 fun _ => 0) (realFin 0 0 0)) (s, []))
  have ok' (o : Out) : accepts r.d (psiOf 0 r o) (psiOf' 0 0 0 r o) := by
    have e : (fun i => (0 : Vec 6 Fq) i • (1 : Fq)) - Mat.app 0 0 = 0 := by rw [app_zero]; funext i; simp
    rwa [psiOf, psiOf', e, scale_zero, scale_zero, smul_zero, smul_zero, add_zero, sub_zero]
  obtain ⟨hs', hm, ⟨e, _⟩ | ⟨_, e, e'⟩⟩ := rest_ready hr hs rfl rfl u
  · exact absurd e (lamOf_ne.2 (ok' _))
  dsimp only at e e'
  rw [e, e'] at u
  exact ⟨_, s', by rw [copier_eq]; exact w _ _ u, hs', hm, signature_short _ (ok' _) _ _, signature_ct ..⟩

end Gyre.Unfiltered.StrongWitness
