import Model.PC.W1
namespace E2E.PC
open Lean.Grind MM Fields Classical Skel
variable {α β : Type} {N : Nat → Prop}

theorem seeds_fail : Seeds N (Prog.fail : Prog VQ VA α) := fun b => b.elim
theorem Seeds.bind {T : Prog VQ VA α} {f : α → Prog VQ VA β} (a : Seeds N T) (b : ∀ x, Seeds N (f x)) : Seeds N (T.bind f) := by
  induction T with
  | ret x => exact b x
  | ask q k ih => exact ⟨a.1, fun y => ih y (a.2 y)⟩
  | coin d k ih => exact fun y => ih y (a y)
theorem seeds_liftV (T : Prog Bytes Y α) : Seeds N (liftV T) := by
  induction T with
  | ret x => trivial
  | ask x k ih => simp only [liftV]; exact ⟨fun _ ⟨_, e⟩ => (nomatch e), fun a => by cases a <;> first | exact ih _ | exact seeds_fail⟩
  | coin d k ih => exact ih
theorem seeds_askVec {n i w} {k : Vec → Prog VQ VA α} (hw : w = .seed → N n) (hk : ∀ v, Seeds N (k v)) :
    Seeds N (askVec (.form n i w) k) :=
  ⟨fun _ ⟨_, e⟩ => by cases e; exact hw rfl, fun a => by cases a <;> first | exact hk _ | exact seeds_fail⟩
theorem seeds_askOut {q} {k : RunOut → Prog VQ VA α} (hq : ∀ n, ¬ Seed q n) (hk : ∀ v, Seeds N (k v)) : Seeds N (askOut q k) :=
  ⟨fun n e => absurd e (hq n), fun a => by cases a <;> first | exact hk _ | exact seeds_fail⟩

section
variable {U : Setup} {cap : Caps} {E : Env} {s : World} {t n : Nat} {P : Proc} {ns : Id → Nat} {cs : List Common}
theorem seeds_onOk {v k} (hk : ∀ e, Seeds N (k e)) : Seeds N (onOk s t P v k) := by
  unfold onOk; split
  · trivial
  · trivial
  · exact hk _
theorem seeds_write {k d} : Seeds N (write U s t P n ns cs k d) := by
  unfold write; split
  · trivial
  · exact ⟨fun _ ⟨_, e⟩ => (nomatch e), fun _ => trivial⟩
theorem seeds_lastEcho {x} : Seeds N (lastEcho U s t P n cs x) :=
  seeds_onOk fun _ => by split <;> first | trivial | exact seeds_fail
theorem seeds_coordinator {o} : Seeds N (coordinator U cap s t P n ns o) := by
  unfold coordinator; split
  · unfold passed; split
    · split <;> first | trivial | exact seeds_fail
    · split
      · exact seeds_fail
      · exact seeds_askVec nofun fun _ => trivial
    · split
      · exact seeds_write
      · exact seeds_fail
  · trivial
theorem seeds_keygenPost {x} (h22 : cs.length = 22 → x.com.sum.Len (2865, 2865) ∧ x.com.word = .none → N n) :
    Seeds N (keygenPost U E s t P n ns cs x) := by
  unfold keygenPost; dsimp only; split
  · split
    · trivial
    · rename_i a b; exact seeds_askVec (fun _ => h22 a (Classical.not_not.1 b)) fun _ => trivial
  split
  · exact seeds_onOk fun _ => seeds_askVec nofun fun _ => trivial
  split
  · exact seeds_onOk fun _ => seeds_askVec nofun fun _ => trivial
  split
  · exact seeds_onOk fun _ => by split <;> first | trivial | exact seeds_write
  · exact seeds_lastEcho
theorem seeds_batchPost {x} : Seeds N (batchPost U s t P n cs x) := by
  unfold batchPost; dsimp only; split
  · exact seeds_onOk fun _ => trivial
  split
  · exact seeds_onOk fun _ => trivial
  · trivial
theorem seeds_begin {k I M} : Seeds N (begin U s t P n cs k I M) := by
  unfold begin; split
  · trivial
  · exact (seeds_liftV _).bind fun _ => trivial
theorem seeds_encResps {i I} (l : List (Sig.NP Int × Nat)) : Seeds N (askEncResps n i I l) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    simp only [askEncResps]
    exact ⟨fun _ ⟨_, e⟩ => (nomatch e), fun a => by cases a <;> first | exact ih.bind fun _ => trivial | exact seeds_fail⟩
theorem seeds_online {k u φ x} : Seeds N (online U E s t P n cs k u φ x) := by
  unfold online; dsimp only; split
  · trivial
  split
  · trivial
  split
  · exact seeds_onOk fun _ => seeds_askVec nofun fun _ => trivial
  split
  · refine seeds_onOk fun _ => (seeds_liftV _).bind fun o => ?_
    cases o with
    | none => trivial
    | some L => exact seeds_askVec nofun fun _ => trivial
  · exact seeds_onOk fun _ => seeds_askVec nofun fun _ => (seeds_encResps _).bind fun _ => trivial
theorem seeds_keyed {u j x} : Seeds N (keyed s t u j x) := by
  unfold keyed; split
  · split
    · split
      · trivial
      · exact seeds_askVec nofun fun _ => by split <;> trivial
    · trivial
  · trivial
theorem seeds_first {a b} : Seeds N (firstReply U cap s t P ns a b) := by
  unfold firstReply; dsimp only; split
  · trivial
  split
  · exact seeds_askOut (fun _ ⟨_, e⟩ => nomatch e) fun _ => trivial
  split
  · exact seeds_fail
  · exact ⟨fun _ ⟨_, e⟩ => (nomatch e), fun _ => seeds_askOut (fun _ ⟨_, e⟩ => nomatch e) fun _ => trivial⟩
end

theorem along_fail {h} {Q : α → VH → Prop} : Along (Prog.fail : Prog VQ VA α) h Q := fun b _ => b.elim
theorem Along.bind {T : Prog VQ VA α} {f : α → Prog VQ VA β} {h} {Q : α → VH → Prop} {Q' : β → VH → Prop}
    (a : Along T h Q) (b : ∀ x h', Q x h' → Along (f x) h' Q') : Along (T.bind f) h Q' := by
  induction T generalizing h with
  | ret x => exact b x h a
  | ask q k ih => exact fun y hy => ih y (a y hy)
  | coin d k ih => exact fun y hy => ih y (a y hy)

end E2E.PC
