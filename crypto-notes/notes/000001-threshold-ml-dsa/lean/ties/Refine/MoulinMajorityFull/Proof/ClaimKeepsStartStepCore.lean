import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartStepOpen
import Refine.MoulinMajorityFull.Proof.LocalChain
import Refine.MoulinMajorityFull.Proof.LocalRulesNext
import Refine.MoulinMajorityFull.Proof.StartHelper
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof Common
variable {G : Setup} {β D O E : Type}

theorem chain_first_step (X : Tables) (run : D → Line → Aeneas.Std.Result (Aeneas.Std.core.result.Result O E × Line))
    (kind : Aeneas.Std.core.result.Result O E → Halt → Prop) (P : Prg (β × Here G))
    (R : Aeneas.Std.core.result.Result O E → Line → β × Here G → Prop)
    (d : D) (h : Host) (hrun : Meets X id kind (run d (Line.start [] (some h))) P (Line.start [] (some h)) R) (hgood : ∀ z ∈ pointsAsked X P.run (Line.start [] (some h)), Risky z → ¬ Bad X z)
    {m' : Option Bytes} {k' : Got → Common.Prog Query Query.Ans (Except Halt (β × Here G))} {l' : Line}
    (hnx : next X P.run ⟨[], some h, [], none, none, false⟩ = .wait m' k' l') :
    ∃ c' h', ({ duty := d } : Chain D).step run h none = .ok (.waiting m', c', h') ∧ c'.duty = d ∧ h' = l'.host.getD h ∧
      c'.tape = l'.made ∧
      ∀ p' : Paused G β, k' = p'.prog → ChainAt X P c' p' := by
  have hm := hrun
  unfold Meets at hm
  have hm := hm hgood
  rw [exec_upto] at hm
  have hn := begin_next X P.run h
  unfold begin at hn
  rw [show (Line.start [] (some h)) = (⟨[], some h, [], none, none, false⟩ : Line) from rfl] at hn hm
  rw [hnx] at hn
  have hw := hn
  rw [hn] at hm
  obtain ⟨t, L', hc', hL, _⟩ := hm (Option.some_ne_none _)
  simp only [id] at hL
  refine ⟨⟨d, L'.made, L'.left⟩, L'.host.getD h, ?_, rfl, by rw [hL], by show L'.made = _; rw [hL], ?_⟩
  · unfold Chain.step
    simp only [Option.map_none, Option.toList_none, List.append_nil]
    erw [hc']
    simp only [Aeneas.Std.bind_tc_ok]
    rw [hL]
    rfl
  · intro p' hk
    obtain ⟨new, hnew, hrep⟩ := upto_host_replay X P.run h [] none m' k' _ hw
    obtain ⟨l'', h1, -⟩ := hrep []
    have hmade : L'.made = new := by rw [hL]; simpa using hnew
    refine ⟨m', l'', ?_⟩
    show upto X P.run (Line.start L'.made none) = _
    rw [hmade, ← hk]
    exact h1

theorem shortPast_start (h : Option Host) : ShortPast (Line.start [] h) := by
  intro c p n hm; simp [Line.start] at hm

theorem admitted_core (k : Kit G) (X : Tables) (ch : Pick) {s : OnState G} {j : Party G} {data : Bytes}
    {parts : List Bytes} {t : MoulinMajority.Task G} {keys : Party G → ℕ} (hT : testsOf X s.1.1 j data = some (parts, t, keys)) {d : Duty G}
    (hO : OpensAt k s j t keys d) (rest : Last (PrepResult G) → Run G β) (h : Host) (f : Feed)
    (hH : HostAt k (if t.attempts = 0 then 0 else 2) h j (s.1.2.2, s.2) f) (hG : G.Ok) (hf : f.u.length = 3)
    (hcalls : h.calls + 5 < 2 ^ 64)
    (hg1 : h.Gives) (hg2 : t.attempts = 0 → h.fresh.2.Gives) (hk : ∀ i ∈ openTargets t j, k.K.key (d.hostKey i))
    (run : Line → Aeneas.Std.Result (Aeneas.Std.core.result.Result O E × Line)) (dq : D)
    (kind : Aeneas.Std.core.result.Result O E → Halt → Prop)
    (R : Aeneas.Std.core.result.Result O E → Line → β × Here G → Prop)
    (hkind : ∀ t e, kind t e → ∃ y, t = .Err y) (hR : ∀ t L b, R t L b → ∃ o, t = .Ok o)
    (hrun : Meets X id kind (run (Line.start [] (some h))) ((startRun k.K d rest).run (Here.begin j t parts))
      (Line.start [] (some h)) R) :
    ∃ (a : Bytes) (c' : Chain D) (h' : Host) (p' : Paused G β) (L : Line), ({ duty := dq } : Chain D).step (fun _ => run) h none = .ok (.waiting (some a), c', h') ∧
      c'.duty = dq ∧ next X (((startRun k.K d rest).run (Here.begin j t parts)).run) ⟨[], some h, [], none, none, false⟩ =
        .wait (some a) p'.prog L ∧ h' = (if t.attempts = 0 then (h.aim 0).fresh.2.fresh.2 else (h.aim 2).fresh.2) ∧ c'.tape = L.made ∧
      (wireAt k X ch (.start j data) s.1.1 (s.1.2.2, s.2) f).1 = some a ∧
      Grows s (joined (wireAt k X ch (.start j data) s.1.1 (s.1.2.2, s.2) f).2.1) ∧
      (joined (wireAt k X ch (.start j data) s.1.1 (s.1.2.2, s.2) f).2.1).1.2.2.1.runs = s.1.2.2.1.runs ++ [firstRun t j] ∧
      (∃ L, (joined (wireAt k X ch (.start j data) s.1.1 (s.1.2.2, s.2) f).2.1).2.2.2 = s.2.2.2 ++ L ∧
        L.length = ((openTargets t j).filter (· ∉ G.corrupt)).length) ∧
      (joined (wireAt k X ch (.start j data) s.1.1 (s.1.2.2, s.2) f).2.1).2.1.pk = s.2.1.pk ∧
      ChainAt X ((startRun k.K d rest).run (Here.begin j t parts)) c' p' ∧
      (if Linking.Helper t j then MirrorEH k.K (joined (wireAt k X ch (.start j data) s.1.1 (s.1.2.2, s.2) f).2.1) s.1.1.links.length p' rest
        else MirrorE k.K (joined (wireAt k X ch (.start j data) s.1.1 (s.1.2.2, s.2) f).2.1) s.1.1.links.length p' rest) ∧
      HostIs k h' p'.H.l.party (wireAt k X ch (.start j data) s.1.1 (s.1.2.2, s.2) f).2.1.2
        (wireAt k X ch (.start j data) s.1.1 (s.1.2.2, s.2) f).2.2 := by
  obtain ⟨a, kk, L, hnx, hLh, hga, hgrow, hruns, hring, hspk⟩ := start_open k X ch hT hO rest h f hH hG hf hcalls hg1 hg2 hk
  have hA : Agree k (fun _ => none) t.attempts h (fun s' p' => if Linking.Helper t j then MirrorEH k.K s' s.1.1.links.length p' rest
      else MirrorE k.K s' s.1.1.links.length p' rest) (fun _ _ _ => True) (wireAt k X ch (.start j data) s.1.1 (s.1.2.2, s.2) f)
      (next X (((startRun k.K d rest).run (Here.begin j t parts)).run) ⟨[], some h, [], none, none, false⟩) := by
    split_ifs with hh
    exacts [start_join_helper k X ch hT hO rest _ h f hH hG hf hcalls hh, start_join k X ch hT hO rest _ h f hH hG hf hcalls hh]
  have hgood : ∀ z ∈ pointsAsked X ((startRun k.K d rest).run (Here.begin j t parts)).run (Line.start [] (some h)),
      Risky z → ¬ Bad X z :=
    fun z hz hr => absurd (start_points X k.K d rest j t parts _ rfl [] z hz hr) (List.not_mem_nil)
  rw [hnx] at hA
  obtain ⟨-, p', hk, hM, hH'⟩ := hA
  obtain ⟨c', h', hstep, hdq, hh', htape, hcat⟩ := chain_first_step X (fun _ => run) kind _ R dq h hrun hgood hnx
  refine ⟨a, c', h', p', L, hstep, hdq, hk ▸ hnx, by rw [hh', hLh]; rfl, htape, hga, hgrow, hruns, hring, hspk, hcat p' hk, hM, ?_⟩
  rw [hh']
  exact hH'
end Refine.MoulinMajorityFull
