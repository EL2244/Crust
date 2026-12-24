import MoulinHelped.Witness.Bytes.RunKeyLateRounds
import MoulinHelped.Witness.Bytes.RunLapFit
import MoulinHelped.Witness.Bytes.RunSeatE
open Common.Hop
noncomputable section
namespace MoulinHelped.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals
open MoulinHelped.ByteMove.Run (Sit kit keyTask dgOf lvl lvl_next Walks)
open MoulinHelped.ByteMove.Run.OnBytes (Script Round Sound Steps yOf lap tK)
theorem kl_inv_next {o : Oracles} {h : Bytes → Dig} {S : Script} {Lo : ByteMove.Run.Low ByteMove.Run.Below o h} {n : ℕ}
    {w : Wires KG} {m : ByteMove.Run.Below} {d : Hosts KG} (iv : KlInv S Lo n univ w m d) : KlInv S Lo (n + 1) ∅ w m d :=
  ⟨iv.1, iv.2.1, iv.2.2.1, iv.2.2.2.1, iv.2.2.2.2.1, fun y my => (lvl_next n y.1).trans (iv.2.2.2.2.2.1 y my), iv.2.2.2.2.2.2.1,
    fun i τ h₁ le => iv.2.2.2.2.2.2.2.1 i τ h₁ (by rw [← lvl_next n i]; exact le), iv.2.2.2.2.2.2.2.2.1, iv.2.2.2.2.2.2.2.2.2.1,
    fun i τ h₁ le => iv.2.2.2.2.2.2.2.2.2.2 i τ h₁ (by rw [← lvl_next n i]; exact le)⟩
variable {Lv : ℕ} {g : Gt kit Lv} {tab : ByteMove.Wit.Tab kit} {h : Bytes → Dig} {pk : Sit → Bytes} {S : Script}
  {Lo : ByteMove.Run.Low ByteMove.Run.Below S.g h} {ct : Sit → Sit → Bytes}

theorem kl_roundsE {d₀ : Hosts KG} {w₀ : Wires KG} {m₀ : ByteMove.Run.Below} (st : KlStart Lv g tab h pk S Lo ct d₀ w₀ m₀)
    (W : Walks) (long : KlLong Lo) (pz : PrZero kit tab) (iv₀ : KlInv S Lo 0 ∅ w₀ m₀ d₀)
    (l₀ : Seen (flagOr kit Lv).V) : ∀ N ≤ 31, ∃ w m d l, Round S ct tab Lo pk N ∅ w m ∧ KlLay S h pk N ∅ d ∧
      KlSame d₀ d ∧ Tabled g l₀ l ∧ KlChain (whole kit Lv) g ((d₀, ((w₀, m₀.1), m₀.2)), l₀)
        (klMoves (lap S ct (yOf h pk)) N) ((d, ((w, m.1), m.2)), l) ∧ KlInv S Lo N ∅ w m d := by
  have FE := ByteMove.Run.OnBytes.lap_fitE ct (yOf h pk) st.ok st.steps st.rid st.nonce
  have F := FE.fit
  intro N
  induction N with
  | zero => exact fun _ => ⟨w₀, m₀, d₀, l₀, st.round, kl_lay0 st.traces st.disk, kl_same_refl _, tabled_refl g l₀, .nil _, iv₀⟩
  | succ N ih =>
    intro hN
    obtain ⟨w, m, d, l, r, ly, sm, tb, ch, iv⟩ := ih (by omega)
    obtain ⟨w1, m1, d1, l1, y1, r1, ly1, sm1, tb1, s1, iv1⟩ := kl_seatE st.table st.hash st.ora st.sound FE pz W st.nonce long
      (n := N) (by omega) (D := ∅) (j := klS 0 (by decide)) (by simp) r ly st.ok iv l
    obtain ⟨w2, m2, d2, l2, y2, r2, ly2, sm2, tb2, s2, iv2⟩ := kl_seatE st.table st.hash st.ora st.sound FE pz W st.nonce long
      (n := N) (by omega) (j := klS 1 (by decide)) (by decide) r1 ly1 st.ok iv1 l1
    obtain ⟨w3, m3, d3, l3, y3, r3, ly3, sm3, tb3, s3, iv3⟩ := kl_seatE st.table st.hash st.ora st.sound FE pz W st.nonce long
      (n := N) (by omega) (j := klS 2 (by decide)) (by decide) r2 ly2 st.ok iv2 l2
    have U : insert (klS 2 (by decide)) (insert (klS 1 (by decide)) (insert (klS 0 (by decide)) ∅)) = (univ : Finset Sit) := by
      decide
    rw [U] at r3 ly3 iv3
    obtain ⟨a, b, c, dm, e, f⟩ := r3
    refine ⟨w3, m3, d3, l3, ⟨a, b, c, dm.next F (by show N < 31; omega), e, fun j => lvl_next N j ▸ f j⟩, kl_lay_next ly3,
      kl_same_trans (kl_same_trans (kl_same_trans sm sm1) sm2) sm3, tabled_trans (tabled_trans (tabled_trans tb tb1) tb2) tb3, ?_, kl_inv_next iv3⟩
    rw [klMoves, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact ch.append (.cons s1 (.cons s2 (.cons s3 (.nil _))))

theorem kl_keygenE {d₀ : Hosts KG} {w₀ : Wires KG} {m₀ : ByteMove.Run.Below} (st : KlStart Lv g tab h pk S Lo ct d₀ w₀ m₀)
    (W : Walks) (long : KlLong Lo) (pz : PrZero kit tab) (iv₀ : KlInv S Lo 0 ∅ w₀ m₀ d₀)
    (l₀ : Seen (flagOr kit Lv).V) : ∃ w m d l, Round S ct tab Lo pk 31 ∅ w m ∧ KlLay S h pk 31 ∅ d ∧ KlSame d₀ d ∧
      Tabled g l₀ l ∧ KlInv S Lo 31 ∅ w m d ∧ ∀ {α β : Type} (rule refuse : Bool) (K : Prog (Play KG) Play.Reply α) (hb : CoordinatorProg KG (β × List ℕ))
        (s : Log KG) (a : α × Option β × Bool) (σ' : (whole kit Lv).σ), (∀ c < 3, c ∉ links hb) →
        Goes (whole kit Lv) g ((d, ((w, m.1), m.2)), l) (meetC kit rule refuse K hb s) a σ' →
        Goes (whole kit Lv) g ((d₀, ((w₀, m₀.1), m₀.2)), l₀)
          (meetC kit rule refuse (klBlock (klMoves (lap S ct (yOf h pk)) 31) K) hb s) a σ' := by
  obtain ⟨w, m, d, l, r, ly, sm, tb, ch, iv⟩ := kl_roundsE st W long pz iv₀ l₀ 31 le_rfl
  refine ⟨w, m, d, l, r, ly, sm, tb, iv, fun rule refuse K hb s a σ' hl u => kl_goes_block kit rule refuse ch hb s ?_ u⟩
  intro x mx
  obtain ⟨n, -, mx⟩ := List.mem_flatMap.1 mx
  simp only [klRound, List.mem_cons, List.not_mem_nil, or_false] at mx
  rcases mx with rfl | rfl | rfl
  · exact ⟨0, _, _, rfl, hl 0 (by decide)⟩
  · exact ⟨1, _, _, rfl, hl 1 (by decide)⟩
  · exact ⟨2, _, _, rfl, hl 2 (by decide)⟩

end MoulinHelped.OnBytes.Witness
