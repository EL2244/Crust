import Model.RO.RGame
import Model.PF2.BlkEnd
/-! One end for all games of forgery. -/
namespace E2E
open MM Fields Classical Skel

/-- The output (k, M, σ) wins if ver accepts it, unless need σ is positive and so many requests on M were launched. -/
structure End : Type 1 where
  need : Bytes → Nat
  ver : Env → Key → Bytes → Bytes → Prog Bytes Y Bool
  e : Nat
structure End.Ok (N : End) : Prop where
  asks : ∀ E k M σ, Asks (fun x => x.length ≠ 52) (N.ver E k M σ)
  bud : ∀ E k M σ, Prog.Budget (fun _ => 1) (N.ver E k M σ) N.e
noncomputable def End.one : End := ⟨fun _ => 1, verifyProg, 3⟩
theorem End.one_ok : End.one.Ok := ⟨PF2.Bk.verify_asks, fun E k M σ => by
  show Prog.Budget _ (verifyProg E k M σ) 3
  unfold verifyProg; split
  · trivial
  · exact ⟨(by decide : 1 ≤ 3), fun _ => ⟨(by decide : 1 ≤ 2), fun _ => ⟨Nat.le_refl 1, fun _ => trivial⟩⟩⟩⟩
/-- c is positive, and c distinct values have P. -/
def Count {ι : Type} (c : Nat) (P : ι → Prop) : Prop := 0 < c ∧ ∃ l : List ι, l.Nodup ∧ c ≤ l.length ∧ ∀ x ∈ l, P x
theorem count_one {ι : Type} {P : ι → Prop} : Count 1 P ↔ ∃ x, P x :=
  ⟨fun ⟨_, l, _, a, b⟩ => match l, a, b with | x :: _, _, b => ⟨x, b x List.mem_cons_self⟩,
   fun ⟨x, h⟩ => ⟨Nat.one_pos, [x], by simp, Nat.le_refl _, fun _ m => List.mem_singleton.1 m ▸ h⟩⟩
/-- Counts pass along a relation that is one to one from right to left. -/
theorem Count.of {ι κ : Type} {c : Nat} {P : ι → Prop} {Q : κ → Prop} (h : Count c P) (R : ι → κ → Prop)
    (a : ∀ x, P x → ∃ y, Q y ∧ R x y) (b : ∀ x x' y, P x → P x' → R x y → R x' y → x = x') : Count c Q := by
  obtain ⟨c0, l, nd, le, all⟩ := h
  have key : ∀ l : List ι, l.Nodup → (∀ x ∈ l, P x) → ∃ u : List κ, u.Nodup ∧ u.length = l.length ∧ ∀ y ∈ u, Q y ∧ ∃ x ∈ l, R x y := fun l => by
    induction l with
    | nil => exact fun _ _ => ⟨[], .nil, rfl, nofun⟩
    | cons x l ih =>
      intro nd all
      obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
      obtain ⟨u, u1, u2, u3⟩ := ih n2 fun z m => all z (List.mem_cons_of_mem _ m)
      obtain ⟨y, y1, y2⟩ := a x (all x List.mem_cons_self)
      refine ⟨y :: u, List.nodup_cons.2 ⟨fun m => ?_, u1⟩, by simp [u2], fun z m => ?_⟩
      · obtain ⟨-, x', m', r⟩ := u3 y m
        exact n1 (b x x' y (all x List.mem_cons_self) (all x' (List.mem_cons_of_mem _ m')) y2 r ▸ m')
      · rcases List.mem_cons.1 m with rfl | m
        · exact ⟨y1, x, List.mem_cons_self, y2⟩
        · exact let ⟨p, x', m', r⟩ := u3 z m; ⟨p, x', List.mem_cons_of_mem _ m', r⟩
  obtain ⟨u, u1, u2, u3⟩ := key l nd all
  exact ⟨c0, u, u1, u2 ▸ le, fun y m => (u3 y m).1⟩

namespace RO
variable {K : Kem1}
/-- RSigned for the request with the session x.1 and the items x.2. -/
def RLaunched (U : Setup) (s : RWorld K) (k : Key) (M : Bytes) (x : Y × List Nat) : Prop :=
  ∃ hd k' th ms, ∃ L : List Id, hd.kind = .batch ∧ hd.kh = some k' ∧ k'.pk = k.pk ∧ ms.length = 32 ∧ L.Nodup ∧ L ⊆ (U.par hd).S ∧
    (U.com hd.desc).need (U.par hd).S.length ≤ L.length ∧ (U.com hd.desc).t ≤ (L.filter (· ∈ inMask ms 16)).length ∧
    (U.par hd).hon L ≠ [] ∧ ∀ i ∈ (U.par hd).hon L, .begun hd x.1 i th x.2 (ms ++ M) ∈ s.log
noncomputable def rforgedN (N : End) (E : Env) (o : Key × Bytes × Bytes) (U : Setup) (s : RWorld K) : BP K Bool :=
  if RBorn s o.1 ∧ ¬ Count (N.need o.2.2) (RLaunched U s o.1 o.2.1) then liftB (N.ver E o.1 o.2.1 o.2.2) else .ret false
theorem rsigned_iff {U : Setup} {s : RWorld K} {k M} : Count 1 (RLaunched U s k M) ↔ RSigned U s k M :=
  count_one.trans ⟨fun ⟨x, hd, k', th, ms, h⟩ => ⟨hd, x.1, k', th, x.2, ms, h⟩, fun ⟨hd, r, k', th, I, ms, h⟩ => ⟨(r, I), hd, k', th, ms, h⟩⟩
theorem rforgedN_one (E o U) (s : RWorld K) : rforgedN .one E o U s = rforged (RSigned U) E o s := by
  unfold rforgedN rforged End.one; simp only [rsigned_iff]
end RO

/-- A share of the late coin has left in run x.1 for the items x.2. -/
def Launched (s : World) (k : Key) (M : Bytes) (x : Nat × List Nat) : Prop :=
  ∃ r k' j v, s.runs[x.1]? = some r ∧ r.hd.kind = .batch ∧ r.hd.kh = some k' ∧ k'.pk = k.pk ∧ s.Said x.1 j (.psi x.2 M) v
/-- The vault answers its last call forge n k M σ by N.ver. -/
noncomputable def forgedN (N : End) (o : Key × Bytes × Bytes) (s : World) : Prog VQ VA Bool :=
  forged (fun s k M => Count (N.need o.2.2) (Launched s k M)) o s
def VH.Asked (h : VH) (n : Nat) (M : Bytes) (x : Nat × List Nat) : Prop := h.Root x.1 n ∧ ∃ j v, h.Formed x.1 j (.psi x.2 M) v
/-- The clause of Legal for forge. -/
def LegalEnd (N : End) (h : VH) (n : Nat) (k : Key) (M σ : Bytes) : Prop :=
  (∃ i p d, h.Stored n i p k d) ∧ h.Root n n ∧ ¬ Count (N.need σ) (h.Asked n M)
/-- The end at the functionalities; msgs holds one entry for each launch. -/
noncomputable def finishN (N : End) (E : Env) (k : FKey) (kr : KSt) (o : PF2.Sg) (msgs : List Bytes) : Prog Bytes Y Bool :=
  match kr.e with
  | some e => if 0 < N.need o.2 ∧ N.need o.2 ≤ msgs.count o.1 then .ret false else N.ver E (k.key E e) o.1 o.2
  | none => .ret false
theorem finishN_one (E k kr o msgs) : finishN .one E k kr o msgs = PF2.finish E k kr o msgs := by
  unfold finishN PF2.finish End.one; simp only [Nat.one_pos, true_and, List.one_le_count_iff]; rfl
theorem finishN_asks {N : End} (h : N.Ok) (E k kr o msgs) : Asks (fun x => x.length ≠ 52) (finishN N E k kr o msgs) ∧
    Prog.Budget (fun _ => 1) (finishN N E k kr o msgs) N.e := by
  unfold finishN; split
  · split
    · exact ⟨trivial, trivial⟩
    · exact ⟨h.asks .., h.bud ..⟩
  · exact ⟨trivial, trivial⟩
noncomputable def prog3N (N : End) (E : Env) (k : FKey) (n : Nat) (A : Adv2) : PF2.PP Bool :=
  (A.via (PF2.fun3 E k n) ({}, {}, [])).bind fun r => PF2.liftP (finishN N E k r.2.2.1 r.1 r.2.2.2)
theorem prog3N_one (E k n A) : prog3N .one E k n A = PF2.prog3 E k n A := by unfold prog3N PF2.prog3; simp only [finishN_one]
/-- The value at which the chain above the lattice part ends. -/
noncomputable def succ3 (N : End) (E : Env) (n : Nat) (A : Adv2) : Rat :=
  fkey.E fun k => if k.pass then PF2.win ((PF2.pool n).realGame (prog3N N E k n A)) [] else 0

end E2E
