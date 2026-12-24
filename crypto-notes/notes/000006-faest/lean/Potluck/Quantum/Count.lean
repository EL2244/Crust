import Potluck.Quantum.Reprog
import Faest.Proof.SimCount
/-! Query counts of the online phase and of the test. -/
namespace Faest.Quantum.Count
open Prog hiding pure bind
open Ctx (tg hasTag)
variable {m d : Nat} {α β : Type} {C : Ctx}

theorem bind_on {S : Sig} {p : S.Q → Bool} {p'} {P : α → Prop} {a : Prog S α} {f : α → QProg S m d β} {n n' : Nat}
    (h : a.AtMost p n) (hP : All P a) (hf : ∀ x, P x → (f x).AtMost p p' n') :
    ((QProg.ofProg a).bind f).AtMost p p' (n + n') := by
  induction a generalizing n with
  | pure a => exact (hf a hP).mono (by omega)
  | unif j k ih => exact fun i => ih i (h i) (hP i)
  | query q k ih =>
    obtain ⟨a, b⟩ := Prog.atMost_query.1 h
    exact QProg.atMost_query.2 ⟨fun e => by have := a e; omega, fun r => (ih r (b r) (hP r)).mono (by
      split <;> rename_i e
      · have := a e; omega
      · omega)⟩

theorem askOver_count (P : Query → Bool) (ov q) : (askOver C ov q).AtMost P (if P q then 1 else 0) := by
  unfold askOver; split
  · trivial
  · exact atMost_ask (S := C.O) q

theorem unused_lt {used : List Nat} {j n} (h : j ∉ used) (hj : j < n) :
    (List.range n).countP (· ∉ j :: used) + 1 ≤ (List.range n).countP (· ∉ used) := by
  obtain ⟨a, b, e⟩ := List.append_of_mem (List.mem_range.2 hj)
  have : ∀ l : List Nat, l.countP (· ∉ j :: used) ≤ l.countP (· ∉ used) := fun l => List.countP_mono_left (by simp)
  have ha := this a; have hb := this b
  rw [e, List.countP_append, List.countP_append, List.countP_cons_of_neg (by simp), List.countP_cons_of_pos (by simpa using h)]
  omega

theorem online_count {P P' : Query → Bool} {pk} {ss : List (Session C)} {cd cf n : Nat}
    (hd : ∀ msg, (C.digest pk msg).AtMost P cd) (hf : ∀ x ∈ ss, ∀ mu, (x.fin mu).AtMost P cf)
    {B : QProg C.PreSig C.P.M d α} (hB : B.AtMost (hits P) P' n) :
    (online C pk ss B).AtMost P P' (n + (cd + cf) * ss.length) := by
  suffices ∀ s : Live C, (B.simulate (oracles C pk ss) (fun s q => s.prog.lookup q) s).AtMost P P'
      (n + (cd + cf) * (List.range ss.length).countP (· ∉ s.used)) by simpa [online] using this {}
  induction B generalizing n with
  | pure a => exact fun _ => trivial
  | unif j k ih => exact fun s i => ih i (hB i) s
  | gate U h k ih => exact ih hB
  | measure b k ih => exact fun s r => ih r (hB r) s
  | qquery x put h k ih =>
    obtain ⟨a, b⟩ := QProg.atMost_qquery.1 hB
    exact fun s => QProg.atMost_qquery.2 ⟨fun e => by have := a e; omega, (ih b s).mono (by
      split <;> rename_i e
      · have := a e; omega
      · omega)⟩
  | query q k ih =>
    obtain ⟨a, b⟩ := QProg.atMost_query.1 hB
    intro s
    cases q with
    | sign _ _ => exact ih _ (b _) s
    | pre => exact ih _ (b _) { s with count := s.count + 1 }
    | ro x =>
      refine (bind_on (P := fun r => r.2 = s) ((askOver_count P _ x).map _) (all_bind.2 (all_of_forall (fun _ => rfl) _))
        fun r e => by rw [e]; exact ih r.1 (b _) s).mono ?_
      simp only [hits] at a ⊢
      by_cases e : P x = true
      · have := a e; simp only [e, ite_true]; omega
      · simp only [e, Bool.false_eq_true, ite_false]; omega
    | fin j msg =>
      simp only [QProg.simulate, oracles]
      split
      · exact ih _ (b _) s
      · rename_i x hx
        obtain ⟨h1, h2⟩ := Option.ite_none_right_eq_some.1 hx
        refine (bind_on (P := fun r => r.2.used = j :: s.used) (n' := n + (cd + cf) * (List.range ss.length).countP (· ∉ j :: s.used))
          ((hd msg).bind fun mu => (hf x (List.mem_of_getElem? h2) mu).map _)
          (all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ => rfl) _)) _))
          fun r e => by rw [← e]; exact ih r.1 (b _) r.2).mono ?_
        have := Nat.mul_le_mul_left (cd + cf) (unused_lt h1.2 (List.getElem?_eq_some_iff.1 h2).1)
        rw [Nat.mul_succ] at this; omega

theorem hits_tag (t : Tag) : hits (C := C) (hasTag t) = Ctx.PreQ.isRO t := by funext q; cases q <;> rfl

theorem halt_count {P P' n} {B : QProg C.PreSig C.P.M d α} (h : B.AtMost P P' n) (j c) : (haltAt C j B c).AtMost P P' n := by
  induction B generalizing n c with
  | pure a => trivial
  | unif _ k ih => exact fun i => ih i (h i) c
  | gate U _ k ih => exact ih h c
  | measure b k ih => exact fun r => ih r (h r) c
  | qquery x put _ k ih => obtain ⟨a, b⟩ := QProg.atMost_qquery.1 h; exact QProg.atMost_qquery.2 ⟨a, ih b c⟩
  | query q k ih =>
    obtain ⟨a, b⟩ := QProg.atMost_query.1 h
    rw [haltAt]; split
    · trivial
    · exact QProg.atMost_query.2 ⟨a, fun r => ih r (b r) _⟩

def costPre (C : Ctx) (t : Tag) : Nat := tg .Hlbl t + (tg .H4 t + (tg .H0 t +
  ((C.P.tau + 1) * tg .H1 t + (C.P.nmult * (tg .H5 t + tg .H5 t) + (tg .H21 t + tg .H22 t)))))

open Ctx in
theorem fresh_count (t : Tag) (k : C.Key) (pk) : AtMost (S := C.O) (hasTag t) (C.freshPresig k pk) (costPre C t) := by
  unfold freshPresig preSign label costPre
  simp only [bind_eq, pure_eq]
  iterate 2 refine Ctx.AtMost.bind0 (atMost_bits _ _) fun _ => ?_
  refine (atMost_hash ..).bind fun _ => (atMost_hash ..).bind fun _ =>
    (atMost_uhash _).bind fun _ => Prog.AtMost.bind ?_ fun _ => Prog.AtMost.bind ?_ fun _ =>
    (atMost_hash ..).bind fun _ => (atMost_hash ..).map _
  · exact (atMost_hashComs _).mono (by simp [length_leaves'])
  · refine (atMost_mapList fun _ _ => (atMost_hash ..).bind fun _ => (atMost_hash ..).map _).mono ?_
    simp [length_labels']

theorem grind_count (t : Tag) (ch2 : C.Ch2) (a mu) (fuel ctr : Nat) :
    AtMost (S := C.O) (hasTag t) (C.grind' ch2 a mu fuel ctr) (fuel * tg .H23 t) := by
  induction fuel generalizing ctr with
  | zero => trivial
  | succ fuel ih =>
    rw [Ctx.grind', Nat.succ_mul, Nat.add_comm (fuel * _)]
    refine (Ctx.atMost_hash ..).bind fun _ => ?_
    split
    · trivial
    · exact ih _

theorem session_count (t w) (p : C.Presig) (mu) : ((session C w p).fin mu).AtMost (hasTag t) (2 ^ 32 * tg .H23 t) := by
  unfold session Ctx.finish Ctx.challenge; generalize 2 ^ 32 = n
  cases w <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · exact ((grind_count ..).map _).map _
  · exact ((sample_noQ _ n).mono (Nat.zero_le _)).map _

theorem halted_count {A : C.QPreForger} {q qs qp} (hA : C.QPreBounded A q qs qp) (t w j pk) (ps : List C.Presig) :
    ((online C pk (ps.map (session C w)) (haltAt C j (A.run pk) 0)).bind (.pure ·.1)).AtMost (hasTag t) (hasTag t)
      (q + (tg .H20 t + 2 ^ 32 * tg .H23 t) * ps.length) := by
  rw [← List.length_map (session C w)]
  refine (online_count (fun _ => Ctx.atMost_hash ..) (fun x hx mu => ?_) (halt_count (hits_tag (C := C) t ▸ (hA pk).1 t) j 0)).map _
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
  exact session_count ..

end Faest.Quantum.Count
