import MoulinHelped.Witness.Bytes.RunKeyLateStep
import MoulinHelped.Witness.Bytes.RunKeysMoves
import MoulinHelped.Witness.Bytes.RunLapE
import MoulinHelped.Witness.Bytes.RunRhoNext
noncomputable section
namespace MoulinHelped.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals
open MoulinHelped.ByteMove.Run (Sit kit keyTask dgOf ridOf commonOf privateOf at' lvl lvl_self lvl_out lvl_other lvl_next Walks)
open MoulinHelped.ByteMove.Run.OnBytes (Script Round Sound Steps yOf lap tK)

def KlInv {o : Oracles} {h : Bytes → Dig} (S : Script) (Lo : ByteMove.Run.Low ByteMove.Run.Below o h) (n : ℕ) (D : Finset Sit)
    (w : Wires KG) (m : ByteMove.Run.Below) (d : Hosts KG) : Prop :=
  (Lo.core m).2.reports = [] ∧ (∀ a ∈ (Lo.core m).2.runs, a.transcript.task = tK) ∧
  w.stored.map (fun x => (x.1, x.2.2.1)) = (Lo.core m).2.stored.map (fun y => (y.1, y.2.1)) ∧
  d.disk.map (fun e => e.1) = (Lo.core m).2.stored.map (fun y => y.1) ∧
  ((Lo.core m).2.stored.map (fun y => y.1)).Nodup ∧ (∀ y ∈ (Lo.core m).2.stored, lvl n D y.1 = 31) ∧ KInv w m ∧
  (∀ (i : Sit) τ, d.traces[i.val]? = some τ → 25 ≤ lvl n D i → τ.r.rho = S.key.rho) ∧
  (∀ e ∈ d.disk, e.2.rho = S.key.rho ∧ e.2.t = S.key.t) ∧ d.traces.length = 3 ∧
  (∀ (i : Sit) τ, d.traces[i.val]? = some τ → 27 ≤ lvl n D i → τ.r.t = S.key.t)

variable {Lv : ℕ} {g : Gt kit Lv} {tab : ByteMove.Wit.Tab kit} {h : Bytes → Dig} {pk : Sit → Bytes} {S : Script}
  {Lo : ByteMove.Run.Low ByteMove.Run.Below S.g h} {ct : Sit → Sit → Bytes}

theorem kl_seatE (hg : ∀ v, (g (.inr v) : (game kit Lv).V v) = tab v)
    (hh : ∀ x, (g (.inr (.inr (.inl (.hash x)))) : Dig) = h x)
    (ho : ∀ q : Box.Ora, (g (.inr (.inl (.inr (.inr q)))) : q.Ans) = S.g q) (u : Sound tab Lo)
    (FE : (lap S ct (yOf h pk)).FitE Lo) (pz : PrZero kit tab) (W : Walks) (nu : ∀ i, (S.ν i).length = 64)
    (long : KlLong Lo)
    {n : ℕ} (hn : n < 31) {D : Finset Sit} {j : Sit} (hj : j ∉ D) {w : Wires KG} {m : ByteMove.Run.Below} {d : Hosts KG}
    (r : Round S ct tab Lo pk n D w m) (ly : KlLay S h pk n D d) (ok : S.Ok) (iv : KlInv S Lo n D w m d) (l : Hop.Seen (flagOr kit Lv).V) :
    ∃ w' m' d' l' y, Round S ct tab Lo pk n (insert j D) w' m' ∧ KlLay S h pk n (insert j D) d' ∧ KlSame d d' ∧
      Tabled g l l' ∧ Step (whole kit Lv) g (.inr ((lap S ct (yOf h pk)).move n j)) ((d, ((w, m.1), m.2)), l) y
        ((d', ((w', m'.1), m'.2)), l') ∧ KlInv S Lo n (insert j D) w' m' d' := by
  obtain ⟨a, b, c, dm, e, f⟩ := r
  obtain ⟨y, w', m', lk, lk', t, d', -, p1, p2, hlk, p3, -, -, p4, x₁, x₂, x₃⟩ := dm.stepE' W.2.2.1 FE hn hj
  have hy26 : n = 30 → 1 < y.length := fun e26 => by
    subst e26
    obtain ⟨⟨A, -, q⟩, -⟩ := dm
    obtain ⟨l₀, hl₀, ho₀⟩ := q j
    rw [lvl_out hj] at ho₀
    rw [hlk] at hl₀; cases hl₀
    obtain ⟨⟨A', -, q'⟩, -⟩ := d'
    obtain ⟨l₁, hl₁, ho₁⟩ := q' j
    rw [lvl_self] at ho₁
    have hol : l₁.isOpen := (ho₁.2.2.2.1 fun u => u.2).1
    obtain ⟨s₀, t₀, -, n₀, r₀, -⟩ := ho₀.1
    refine long j.val lk w m _ _ y w' m' hlk t₀ n₀ r₀ ?_ ?_ t ⟨l₁, hl₁, hol⟩
    · rw [t₀, s₀]; show j ∈ tK.partyList; rw [kl_olds]; simp
    · rw [t₀]; show tK.partyList.length = 3; rw [kl_olds]; simp; rfl
  obtain ⟨τ, hτ, kt⟩ := ly.traces j
  rw [lvl_out hj] at kt
  have lv : τ.live := kt.2.2.2.2.2.2.1
  have free : τ.stores → d.read kit (kit.host τ.party) τ.new = none := fun _ => by
    rw [kt.1]; exact kl_read_none ly (by rw [lvl_out hj]; omega) _
  obtain ⟨l', st, tl⟩ := kl_reply_whole hg hh ho u (c := j.val) hτ lv free t l
  refine ⟨w', m', _, l', _, ⟨a.step u t, ⟨p1.trans b.1, p2.trans b.2⟩, by simp [p3, c], d', fun x mx => ?_, fun i hi => ?_⟩,
    ?_, kl_same_replied .., tl, st, ?_⟩
  · rw [p4] at mx
    rcases List.mem_append.1 mx with mx | mx
    · by_cases s : n = 30
      · subst s; rw [if_pos (show (lap S ct _).st 30 from rfl), List.mem_singleton] at mx; subst mx; exact ⟨rfl, rfl⟩
      · rw [if_neg (show ¬ (lap S ct _).st n from s)] at mx; cases mx
    · exact e x mx
  · rw [p4]
    by_cases s : i = j
    · subst s; rw [lvl_self] at hi; obtain rfl : n = 30 := by omega
      exact ⟨lk'.keys, List.mem_append_left _ (by rw [if_pos (show (lap S ct _).st 30 from rfl)]; exact List.mem_singleton.2 rfl)⟩
    · rw [lvl_other s] at hi; exact (f i hi).imp fun _ => List.mem_append_right _
  · have tr := kl_traces_replied S.g h d j.val τ ((lap S ct (yOf h pk)).common n)
      (privateOf (lap S ct (yOf h pk)).t (at' (lap S ct (yOf h pk)).t n) ((lap S ct (yOf h pk)).B n) (lap S ct (yOf h pk)).ct j) (decide (τ.stores ∧ ∃ b ∈ some y, 1 < b.length))
    have dk := kl_disk_replied S.g h d j.val τ ((lap S ct (yOf h pk)).common n)
      (privateOf (lap S ct (yOf h pk)).t (at' (lap S ct (yOf h pk)).t n) ((lap S ct (yOf h pk)).B n) (lap S ct (yOf h pk)).ct j) (decide (τ.stores ∧ ∃ b ∈ some y, 1 < b.length))
    have lt : j.val < d.traces.length := (List.getElem?_eq_some_iff.1 hτ).1
    have kt' : KlTr S h pk j (n + 1) (τ.next h ((lap S ct (yOf h pk)).common n) (privateOf (lap S ct (yOf h pk)).t (at' (lap S ct (yOf h pk)).t n) ((lap S ct (yOf h pk)).B n) (lap S ct (yOf h pk)).ct j)) :=
      ⟨kt.1, kt.2.1, kt.2.2.1, kt.2.2.2.1, kt.2.2.2.2.1, by simp only [Trace.next, kt.2.2.2.2.2.1], kt.2.2.2.2.2.2.1,
        fun _ => kl_dg ct nu kt _, by rw [kl_next_name]; exact kt.2.2.2.2.2.2.2.2⟩
    have ne (i : Sit) (s : i ≠ j) : i.val ≠ j.val := fun e => s (Fin.ext e)
    refine ⟨fun i => ?_, fun e me => ?_, fun i hi => ?_⟩
    · by_cases s : i = j
      · subst s; rw [tr, List.getElem?_set_self lt, lvl_self]; exact ⟨_, rfl, kt'⟩
      · rw [tr, List.getElem?_set_ne (ne i s).symm, lvl_other s]; exact ly.traces i
    · rw [dk] at me
      split_ifs at me with sto
      · rcases List.mem_cons.1 me with rfl | me
        · have sn : n = 30 := by
            have := (of_decide_eq_true sto).1
            simp only [Trace.stores, kt.2.2.2.2.1, kt.2.2.2.1, kt.2.2.2.2.2.1, if_true] at this
            exact this.2
          subst sn
          refine ⟨by rw [kt.1, lvl_self], kt.2.2.1, kl_dg ct nu kt (privateOf (lap S ct (yOf h pk)).t (at' (lap S ct (yOf h pk)).t 30)
            ((lap S ct (yOf h pk)).B 30) (lap S ct (yOf h pk)).ct j), by rw [kl_next_name]; exact kt.2.2.2.2.2.2.2.2, _, ?_, rfl, rfl⟩
          rw [kt.1, tr, List.getElem?_set_self lt]
        · obtain ⟨l27, ro, na, ol, τ₁, h₁, rh, tt⟩ := ly.disk e me
          have s : e.1 ≠ j := fun s => by rw [s, lvl_out hj] at l27; omega
          refine ⟨by rw [lvl_other s]; exact l27, ro, na, ol, τ₁, ?_, rh, tt⟩
          rw [tr, List.getElem?_set_ne (ne e.1 s).symm]; exact h₁
      · obtain ⟨l27, ro, na, ol, τ₁, h₁, rh, tt⟩ := ly.disk e me
        have s : e.1 ≠ j := fun s => by rw [s, lvl_out hj] at l27; omega
        refine ⟨by rw [lvl_other s]; exact l27, ro, na, ol, τ₁, ?_, rh, tt⟩
        rw [tr, List.getElem?_set_ne (ne e.1 s).symm]; exact h₁
    · by_cases s : i = j
      · subst s; rw [lvl_self] at hi; obtain rfl : n = 30 := by omega
        have hy : 1 < y.length := by
          obtain ⟨⟨A, -, q⟩, -⟩ := dm
          obtain ⟨l₀, hl₀, ho₀⟩ := q i
          rw [lvl_out hj] at ho₀
          rw [hlk] at hl₀; cases hl₀
          obtain ⟨⟨A', -, q'⟩, -⟩ := d'
          obtain ⟨l₁, hl₁, ho₁⟩ := q' i
          rw [lvl_self] at ho₁
          have hol : l₁.isOpen := (ho₁.2.2.2.1 fun u => u.2).1
          obtain ⟨s₀, t₀, -, n₀, r₀, -⟩ := ho₀.1
          refine long i.val lk w m _ _ y w' m' hlk t₀ n₀ r₀ ?_ ?_ t ⟨l₁, hl₁, hol⟩
          · rw [t₀, s₀]; show i ∈ tK.partyList; rw [kl_olds]; simp
          · rw [t₀]; show tK.partyList.length = 3; rw [kl_olds]; simp; rfl
        have sto : decide (τ.stores ∧ ∃ b ∈ some y, 1 < b.length) = true := decide_eq_true ⟨by
          simp [Trace.stores, kt.2.2.2.2.1, kt.2.2.2.1, kt.2.2.2.2.2.1], y, rfl, hy⟩
        rw [dk, sto, if_pos rfl, ← kt.1]
        exact ⟨_, List.mem_cons_self⟩
      · rw [lvl_other s] at hi
        obtain ⟨r₁, m₁⟩ := ly.stored i hi
        refine ⟨r₁, ?_⟩
        rw [dk]; split_ifs
        exacts [List.mem_cons_of_mem _ m₁, m₁]
  · obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11⟩ := iv
    have keep (i : Sit) (hi : lvl n D i = 31) : lvl n (insert j D) i = 31 := by
      by_cases s : i = j
      · subst s; rw [lvl_out hj] at hi; omega
      · rw [lvl_other s]; exact hi
    have tr := kl_traces_replied S.g h d j.val τ ((lap S ct (yOf h pk)).common n)
      (privateOf (lap S ct (yOf h pk)).t (at' (lap S ct (yOf h pk)).t n) ((lap S ct (yOf h pk)).B n) (lap S ct (yOf h pk)).ct j)
      (decide (τ.stores ∧ ∃ b ∈ some y, 1 < b.length))
    have dk := kl_disk_replied S.g h d j.val τ ((lap S ct (yOf h pk)).common n)
      (privateOf (lap S ct (yOf h pk)).t (at' (lap S ct (yOf h pk)).t n) ((lap S ct (yOf h pk)).B n) (lap S ct (yOf h pk)).ct j)
      (decide (τ.stores ∧ ∃ b ∈ some y, 1 < b.length))
    have ltj : j.val < d.traces.length := (List.getElem?_eq_some_iff.1 hτ).1
    have τn : τ.n = n := kt.2.2.2.2.2.1
    have τs : τ.party = j := kt.1
    have rho' : 25 ≤ n + 1 → (τ.next h ((lap S ct (yOf h pk)).common n)
        (privateOf (lap S ct (yOf h pk)).t (at' (lap S ct (yOf h pk)).t n) ((lap S ct (yOf h pk)).B n) (lap S ct (yOf h pk)).ct j)).r.rho
          = S.key.rho := fun le => by
      by_cases e24 : n = 24
      · subst e24; rw [← τs]; exact kl_next_rho24 ok nu τn kt.2.2.2.1
      · rw [kl_next_rho_keep (by rw [τn]; exact e24)]
        exact i8 j τ hτ (by rw [lvl_out hj]; omega)
    refine ⟨x₂ i1, x₃ i2, ?_, ?_, ?_, ?_, kinv_reply pz u t rfl i7, fun i τ₁ h₁ le => ?_, fun e me => ?_, by rw [tr, List.length_set]; exact i10, fun i τ₁ h₁ le => ?_⟩
    rotate_left 4
    · rw [tr] at h₁
      by_cases s : i = j
      · subst s
        rw [List.getElem?_set_self ltj] at h₁; cases h₁
        exact rho' (by rw [lvl_self] at le; exact le)
      · rw [List.getElem?_set_ne (fun c => s (Fin.ext c.symm))] at h₁
        exact i8 i τ₁ h₁ (by rwa [lvl_other s] at le)
    · rw [dk] at me
      split_ifs at me with sto
      · rcases List.mem_cons.1 me with rfl | me
        · have sn : n = 30 := by
            have := (of_decide_eq_true sto).1
            simp only [Trace.stores, kt.2.2.2.2.1, kt.2.2.2.1, kt.2.2.2.2.2.1, if_true] at this
            exact this.2
          subst sn
          refine ⟨rho' (by omega), ?_⟩
          rw [kl_next_T_keep (by rw [τn]; decide)]
          exact i11 j τ hτ (by rw [lvl_out hj]; omega)
        · exact i9 e me
      · exact i9 e me
    · rw [tr] at h₁
      by_cases s : i = j
      · subst s
        rw [List.getElem?_set_self ltj] at h₁; cases h₁
        rw [lvl_self] at le
        by_cases e26 : n = 26
        · subst e26; rw [← τs]; exact kl_next_T26 ok nu τn kt.2.2.2.1
        · rw [kl_next_T_keep (by rw [τn]; exact e26)]
          exact i11 i τ hτ (by rw [lvl_out hj]; omega)
      · rw [List.getElem?_set_ne (fun c => s (Fin.ext c.symm))] at h₁
        exact i11 i τ₁ h₁ (by rwa [lvl_other s] at le)
    rotate_left 2
    · by_cases e : n = 30
      · rw [if_pos (show (lap S ct (yOf h pk)).st n from e)] at x₁
        obtain ⟨v, hv⟩ := x₁
        rw [hv, List.map_cons, List.nodup_cons]
        refine ⟨fun m₀ => ?_, i5⟩
        obtain ⟨y₀, my, ey⟩ := List.mem_map.1 m₀
        have := i6 y₀ my; rw [ey, lvl_out hj] at this; omega
      · rw [if_neg (show ¬ (lap S ct (yOf h pk)).st n from e)] at x₁
        rw [x₁]; exact i5
    · by_cases e : n = 30
      · rw [if_pos (show (lap S ct (yOf h pk)).st n from e)] at x₁
        obtain ⟨v, hv⟩ := x₁
        rw [hv]
        intro y₀ my
        rcases List.mem_cons.1 my with rfl | my
        · exact lvl_self j ▸ (by rw [e])
        · exact keep _ (i6 y₀ my)
      · rw [if_neg (show ¬ (lap S ct (yOf h pk)).st n from e)] at x₁
        rw [x₁]; exact fun y₀ my => keep _ (i6 y₀ my)
    · rw [p4]
      by_cases e : n = 30
      · rw [if_pos (show (lap S ct (yOf h pk)).st n from e)] at x₁ ⊢
        obtain ⟨v, hv⟩ := x₁
        rw [hv]; simp only [List.singleton_append, List.map_cons, i3]
      · rw [if_neg (show ¬ (lap S ct (yOf h pk)).st n from e)] at x₁ ⊢
        rw [x₁, List.nil_append]; exact i3
    · have dk := kl_disk_replied S.g h d j.val τ ((lap S ct (yOf h pk)).common n)
        (privateOf (lap S ct (yOf h pk)).t (at' (lap S ct (yOf h pk)).t n) ((lap S ct (yOf h pk)).B n) (lap S ct (yOf h pk)).ct j)
        (decide (τ.stores ∧ ∃ b ∈ some y, 1 < b.length))
      rw [dk]
      by_cases e : n = 30
      · have sto : decide (τ.stores ∧ ∃ b ∈ some y, 1 < b.length) = true := decide_eq_true ⟨by
          simp [Trace.stores, kt.2.2.2.2.1, kt.2.2.2.1, kt.2.2.2.2.2.1, e], y, rfl, hy26 e⟩
        rw [if_pos (show (lap S ct (yOf h pk)).st n from e)] at x₁
        obtain ⟨v, hv⟩ := x₁
        rw [sto, if_pos rfl, hv, List.map_cons, List.map_cons, i4, kt.1]
      · have sto : decide (τ.stores ∧ ∃ b ∈ some y, 1 < b.length) = false := decide_eq_false fun ⟨st', _⟩ => e (by
          simp [Trace.stores, kt.2.2.2.2.1, kt.2.2.2.1, kt.2.2.2.2.2.1] at st'; exact st')
        rw [if_neg (show ¬ (lap S ct (yOf h pk)).st n from e)] at x₁
        rw [sto, if_neg Bool.false_ne_true, x₁]; exact i4

end MoulinHelped.OnBytes.Witness
