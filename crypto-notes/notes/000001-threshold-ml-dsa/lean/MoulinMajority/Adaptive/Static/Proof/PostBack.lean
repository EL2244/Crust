-- Counterpart under static corruption: `MoulinMajority.Proof.PostBack`.
import MoulinMajority.Adaptive.Static.Proof.Invariants.Defs
import MoulinMajority.Adaptive.Static.Proof.Invariants.Run
import MoulinMajority.Adaptive.Static.Proof.PostLocal
import MoulinMajority.Adaptive.Static.Proof.PostPlan
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open MoulinMajority.Check (setBack setBack_cons)
variable {G : Setup} {ρ : Task G → Plan} {w w' : World G} (k : ℕ) (ω : Draw G)

theorem setBack_append {K V : Type} (l t : List (K × V)) (v : V) : ∃ l', setBack (l ++ t) k v = l' ++ setBack t k v := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    obtain ⟨l', e⟩ := ih
    exact ⟨_ :: l', by rw [List.cons_append, setBack_cons, e]; rfl⟩
theorem idxOf_suffix {l t : List (SessionId G × Table G)} (h : t <:+ l) {I : SessionId G} {n : ℕ}
    (e : (t.reverse.map (·.1)).idxOf? I = some n) : (l.reverse.map (·.1)).idxOf? I = some n := by
  obtain ⟨l', rfl⟩ := h
  simp only [List.reverse_append, List.map_append, List.idxOf?, List.findIdx?_append] at e ⊢
  rw [e]; rfl
theorem index_suffix (h : w.tables <:+ w'.tables) {d : Transcript G} {n : ℕ} (e : w.index d = some n) : w'.index d = some n := by
  unfold World.index at e ⊢
  cases hr : d.sid with
  | none => rw [hr] at e; cases e
  | some I => rw [hr] at e; exact idxOf_suffix h e
theorem passedAt_put : (w.put k ω).PassedAt k ↔ w.PassedAt k := by
  simp only [World.PassedAt, put_passed, List.map_reverse, put_keys]
theorem grows_put (hw : w.Tidy ρ) (g : w.Grows w') : (w.put k ω).Grows (w'.put k ω) := by
  obtain ⟨tb, tg, ps, rn, hd⟩ := g
  refine ⟨?_, by simpa using tg, by simpa using ps, fun c a h => ?_, fun c a b ha hb => ?_⟩
  rotate_left 2
  · rw [post_put_get, Option.map_eq_some_iff] at ha hb
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    simpa only [putRun_dg, putRun_own1] using hd c a b ha hb
  · obtain ⟨l, e⟩ := tb
    obtain ⟨l', e'⟩ := setBack_append k l w.tables ω.1
    exact ⟨l', by rw [put_tables, put_tables, ← e, e']⟩
  · rw [post_put_get, Option.map_eq_some_iff] at h
    obtain ⟨a, h, rfl⟩ := h
    obtain ⟨b, hb, s1, s2, s3, s4, s5, s6, s7, s8⟩ := rn c a h
    have fa := hw.runs c a h
    have idxa : w'.index a.transcript = w.index a.transcript := by
      by_cases hp : a.transcript.past = []
      · simp only [World.index, Transcript.sid, hp, List.getLast?_nil, Option.map_none, Option.bind_none]
      · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (fa.mate hp).2
        rw [hn, index_suffix tb hn]
    have drew2 (h2 : 2 ≤ a.transcript.past.length) : w'.Drew k b ↔ w.Drew k a := by
      have hp : a.transcript.past ≠ [] := List.ne_nil_of_length_pos (by omega)
      have rid : b.transcript.sid = a.transcript.sid := by
        obtain ⟨l, e⟩ := s3
        simp only [Transcript.sid, ← e, s2, List.getLast?_append_of_ne_nil _ hp]
      have b2 : 2 ≤ b.transcript.past.length := h2.trans s3.length_le
      simp only [World.Drew, s1, s2, index_rid rid, idxa, h2, b2, true_and]
    refine ⟨w'.putRun k ω b, by rw [post_put_get, hb]; rfl, by simpa using s1, by simpa using s2, by simpa using s3,
      by simpa using s4, fun hp => by simpa using s5 (by simpa using hp), fun hp => ?_, fun hk => by simpa using s7 (by simpa using hk),
      fun hw' => ?_⟩
    · simp only [putRun_dg] at hp
      refine ⟨by simpa using (s6 hp).1, ?_⟩
      rw [putRun_own2, putRun_own2, drew2 hp, (s6 hp).2, s1]
    · obtain rfl := s8 (by simpa using hw')
      unfold World.putRun
      exact if_congr (by simp only [World.Drew, idxa]) rfl rfl
theorem post_lookup_suffix {l l' : List (SessionId G × Table G)} (hn : (l'.map (·.1)).Nodup) (h : l <:+ l') {I : SessionId G}
    (hI : I ∈ l.map (·.1)) : l'.lookup I = l.lookup I := by
  obtain ⟨m, rfl⟩ := h
  induction m with
  | nil => rfl
  | cons x m ih =>
    rw [List.cons_append, List.map_cons, List.nodup_cons] at hn
    have ne : x.1 ≠ I := fun e => hn.1 (e ▸ List.map_append .. ▸ List.mem_append_right _ hI)
    obtain ⟨x1, x2⟩ := x
    have : (I == x1) = false := by simpa using fun t => ne t.symm
    simp only [List.cons_append, List.lookup, this]
    exact ih hn.2
theorem log_le_past (hw : w.Tidy ρ) {c : ℕ} {a : PrepRun G} (hc : w.runs[c]? = some a) : a.log.length ≤ a.transcript.past.length + 1 := by
  have e := congrArg List.length (hw.runs c a hc).sent
  simp only [List.length_map, List.length_reverse] at e
  have := PartySteps.length_sent_le (steps ρ a) a.transcript.gots
  rw [Transcript.length_gots] at this; omega
theorem seen_back (hG : G.Ok) (_hρ : Fitting ρ) (hw : w.Tidy ρ) (g : w.Grows w') (h : w'.Sane ρ) : w.Seen := by
  intro a ha y hy
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨b, hb, s1, s2, s3, s4, s5, s6, s7, s8⟩ := g.runs c a hc
  rw [h.seen b (List.mem_of_getElem? hb) y (s4.subset hy)]
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 (List.mem_reverse.2 hy)
  have nl : n < a.log.length := by simpa using (List.getElem?_eq_some_iff.1 hn).1
  have lp := log_le_past hw hc
  rcases Nat.eq_zero_or_pos n with n0 | n1
  · subst n0
    exact body_sight hG hw hc hn (fun h => absurd h (by omega)) (fun h => absurd h (by omega)) fun _ d x hx =>
      absurd hx (by simp)
  have hp : a.transcript.past ≠ [] := List.ne_nil_of_length_pos (by omega)
  have rid : b.transcript.sid = a.transcript.sid := by
    obtain ⟨l, e⟩ := s3
    simp only [Transcript.sid, ← e, s2, List.getLast?_append_of_ne_nil _ hp]
  have tab : (b.transcript.sid.bind (w'.tables.lookup ·)) = a.transcript.sid.bind (w.tables.lookup ·) := by
    obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 (show a.transcript.sid.isSome by
      have := ((hw.runs c a hc).mate hp).2; unfold World.index at this; cases e : a.transcript.sid <;> simp_all)
    have mem : I ∈ w.tables.map (·.1) := by
      have := ((hw.runs c a hc).mate hp).2
      simp only [World.index, hI, Option.bind_some, Option.isSome_iff_exists, List.idxOf?, List.findIdx?_eq_some_iff_getElem] at this
      obtain ⟨m, hm, e, -⟩ := this
      have := List.getElem_mem hm
      simp only [beq_iff_eq] at e
      rw [e, List.map_reverse, List.mem_reverse] at this; exact this
    rw [rid, hI, Option.bind_some, Option.bind_some, post_lookup_suffix h.tables g.tables mem]
  refine body_sight hG hw hc hn (fun _ => ?_) (fun n2 => ?_) fun h0 d x hx => ?_
  · funext j; simp only [World.own, s1, tab, s5 hp]
  · exact ⟨(s6 (by omega)).2, fun h0 => (s6 (by omega)).1 h0⟩
  · exact g.held c a b hc hb h0 d _ x (.inl (hx.trans_le (Packed.place_le_of (by omega))))

end MoulinMajority.Adaptive
