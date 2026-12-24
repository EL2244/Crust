import Model.RO.RGame
import Model.PE.Shift
import Model.PA.Open2
/-! Key generations, counted by run. -/
namespace E2E.SG
open MM Classical Skel E2E E2E.RO
variable {K : Kem1} {s t : RWorld K} {g m : Nat}

/-- Place x.2 has sent a sealed message in the key generation x.1. -/
def Logs (s : RWorld K) (x : Y × Id) : Prop :=
  ∃ hd : Head, hd.kind = .keygen ∧ ((∃ r th, .tagged hd x.1 x.2 r th ∈ s.log) ∨ .failed hd x.1 x.2 ∈ s.log)
/-- There are at most g such pairs. -/
def Few (g : Nat) (s : RWorld K) : Prop := ∀ l : List (Y × Id), l.Nodup → (∀ x ∈ l, Logs s x) → l.length ≤ g
def Full (m : Nat) (s : RWorld K) (rid : Y) : Prop := ∃ L : List Id, L.Nodup ∧ m ≤ L.length ∧ ∀ i ∈ L, Logs s (rid, i)
def Stays (U : Setup) (m : Nat) : Prop := ∀ d, m + (U.com d).f ≤ (U.com d).N
/-- The command q is a third or later reply to P in a key generation, before the commit point. -/
def Due (s : RWorld K) (q : RCmd K) (P : RProc K) (rid : Y) : Prop :=
  (∃ h x sum rc, q = .reply h x sum rc ∧ s.procs[h]? = some P) ∧ P.dead = false ∧ P.rid = some rid ∧ P.cs = none ∧ P.hd.kind = .keygen ∧
    P.t.dead P.i = false ∧ 2 ≤ (P.t.tr P.i).length
def Each (p : Y → Prop) (l : List Y) : Prop := ∀ y ∈ l, p y

theorem Logs.mono (h : s.log ⊆ t.log) {x} : Logs s x → Logs t x :=
  fun ⟨hd, a, b⟩ => ⟨hd, a, b.imp (fun ⟨r, th, c⟩ => ⟨r, th, h c⟩) fun c => h c⟩
theorem Few.back (h : s.log ⊆ t.log) (f : Few g t) : Few g s := fun l n a => f l n fun x e => (a x e).mono h
theorem Full.mono (h : s.log ⊆ t.log) {y} : Full m s y → Full m t y := fun ⟨L, a, b, c⟩ => ⟨L, a, b, fun i e => (c i e).mono h⟩
theorem gather : ∀ R : List Y, R.Nodup → Each (Full m s) R →
    ∃ l : List (Y × Id), l.Nodup ∧ (∀ x ∈ l, Logs s x ∧ x.1 ∈ R) ∧ R.length * m ≤ l.length
  | [], _, _ => ⟨[], .nil, nofun, by simp⟩
  | r :: R, n, h => by
    obtain ⟨l, a, b, c⟩ := gather R (List.nodup_cons.1 n).2 fun y e => h y (List.mem_cons_of_mem _ e)
    obtain ⟨L, d, e, f⟩ := h r List.mem_cons_self
    refine ⟨L.map (r, ·) ++ l, List.nodup_append.2 ⟨List.Pairwise.map _ (fun _ _ k e => k (Prod.mk.inj e).2) d, a, fun x hx y hy q => ?_⟩,
      fun x hx => ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact (List.nodup_cons.1 n).1 (by have := (b y hy).2; rwa [← q] at this)
    · rcases List.mem_append.1 hx with u | u
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 u; exact ⟨f i hi, List.mem_cons_self⟩
      · exact ⟨(b x u).1, List.mem_cons_of_mem _ (b x u).2⟩
    · rw [List.length_append, List.length_map, List.length_cons, Nat.succ_mul]; omega
/-- One more full session finds room under the smaller cap. -/
theorem Few.room (f : Few g s) (hm : 0 < m) (n : s.kgs.Nodup) (a : Each (Full m s) s.kgs) {y} (b : Full m s y) :
    y ∈ s.kgs ∨ s.kgs.length < g / m := byContradiction fun c => by
  obtain ⟨l, d, e, k⟩ := gather (y :: s.kgs) (List.nodup_cons.2 ⟨fun u => c (.inl u), n⟩) (List.forall_mem_cons.2 ⟨b, a⟩)
  exact c (.inr ((Nat.le_div_iff_mul_le hm).2 (Nat.le_trans k (f l d fun x u => (e x u).1))))
theorem full_of {U : Setup} {p hd name rid} (h : Stays U m) (ok : (U.par hd).Ok) (k : hd.kind = .keygen) (ad : RAdmit U s p hd name)
    (o : Opens U s hd rid) : Full m s rid := by
  have a := ad.2.2.2
  rw [k] at a
  have b := PE.hon_len ok (PE.S_nodup ok) (List.Subset.refl _)
  have c := PA.parties_len (U.fit hd.desc).2.2.1
  have d : (U.par hd).S.length = (U.com hd.desc).parties.length := by
    show (hd.W.map oldId).length = _
    rw [List.length_map, Head.W, if_neg (by simp [k])]
    exact congrArg _ a.2.1
  have e : (U.par hd).f = (U.com hd.desc).f := rfl
  have := h hd.desc
  refine ⟨(U.par hd).hon (U.par hd).S, (PE.S_nodup ok).filter _, by omega, fun i q => ⟨hd, k, ?_⟩⟩
  have q' := PE.mem_hon.2 ⟨List.mem_append_left (U.par hd).N (PE.mem_hon.1 q).1, (PE.mem_hon.1 q).2⟩
  exact o.2.imp (fun ⟨r, th, x⟩ => ⟨r, th, x i q'⟩) fun x => x i q'

end E2E.SG
