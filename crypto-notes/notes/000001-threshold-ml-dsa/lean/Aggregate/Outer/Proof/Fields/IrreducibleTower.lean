import Aggregate.Outer.Statement.BaseField


open Polynomial

namespace Aggregate.Circuit

def comb : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, m => (if m % 2 = 1 then c else 0) ^^^ comb cs (m / 2)

theorem ev_comb_mem (S : Submodule (ZMod 2) K64) :
    ∀ (cols : List ℕ) (m : ℕ), (∀ c ∈ cols, ev xK c ∈ S) → ev xK (comb cols m) ∈ S
  | [], _, _ => by simp [comb]
  | c :: cs, m, h => by
    rw [comb, ev_xor]
    refine S.add_mem ?_ (ev_comb_mem S cs _ fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    split_ifs
    · exact h c List.mem_cons_self
    · simp

theorem li_of_cert {ι : Type} [Fintype ι] (hcard : Fintype.card ι = 64) (v : ι → K64)
    (cols inv : List ℕ) (hcols : ∀ c ∈ cols, ∃ i, ev xK c = v i)
    (hinv : inv.map (comb cols) = (List.range 64).map (2 ^ ·)) :
    LinearIndependent (ZMod 2) v := by
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by rw [hcard, finrank_K64])
  have hS : ∀ c ∈ cols, ev xK c ∈ Submodule.span (ZMod 2) (Set.range v) := by
    intro c hc
    obtain ⟨i, hi⟩ := hcols c hc
    rw [hi]; exact Submodule.subset_span ⟨i, rfl⟩
  have hpow : ∀ i < 64, xK ^ i ∈ Submodule.span (ZMod 2) (Set.range v) := by
    intro i hi
    have : 2 ^ i ∈ inv.map (comb cols) := by
      rw [hinv]; exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
    obtain ⟨m, -, hm⟩ := List.mem_map.1 this
    rw [← ev_two_pow, ← hm]
    exact ev_comb_mem _ cols m hS
  let pb := AdjoinRoot.powerBasis fK_ne_zero
  rw [← pb.basis.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [pb.basis_eq_pow]
  have hdim : pb.dim = 64 := (AdjoinRoot.powerBasis_dim fK_ne_zero).trans fK_natDegree
  have hi : (i : ℕ) < 64 := lt_of_lt_of_eq i.2 hdim
  exact hpow i hi

def mulpow (acc a : ℕ) : ℕ → ℕ
  | 0 => acc
  | e + 1 => mulm fKn 64 (mulpow acc a e) a

theorem ev_mulpow (acc a : ℕ) (ha : a < 2 ^ 64) :
    ∀ e, ev xK (mulpow acc a e) = ev xK acc * ev xK a ^ e
  | 0 => by simp [mulpow]
  | e + 1 => by rw [mulpow, ev_mulm xK fKn 64 ev_xK _ _ ha, ev_mulpow acc a ha e]; ring

def aesW : ℕ := 233317187178767958
def t1W : ℕ := 4649888325312328428
def t2W : ℕ := 16820830284098177968
def t3W : ℕ := 17102365122859196996

noncomputable def aK : K64 := ev xK aesW
noncomputable def t1K : K64 := ev xK t1W
noncomputable def t2K : K64 := ev xK t2W
noncomputable def t3K : K64 := ev xK t3W

theorem aK_root : aK ^ 8 + aK ^ 4 + aK ^ 3 + aK + 1 = 0 := by
  have hb : aesW < 2 ^ 64 := by decide +kernel
  have h : mulpow 1 aesW 8 ^^^ mulpow 1 aesW 4 ^^^ mulpow 1 aesW 3 ^^^ aesW ^^^ 1 = 0 := by
    decide +kernel
  have := congrArg (ev xK) h
  unfold aK
  simpa only [ev_xor, ev_mulpow _ _ hb, ev_one, one_mul, ev_zero] using this

def towerW (j : ℕ) : ℕ :=
  mulpow (mulpow (mulpow (mulpow 1 aesW (j % 8)) t1W (j / 8 % 2)) t2W (j / 16 % 2)) t3W (j / 32 % 2)

def towerLit : List ℕ := [1, 233317187178767958, 5847396588373319944, 909273441170553857,
  13425015913296524956, 13413663147086793287, 5077413140227349505, 4906863661133905360,
  4649888325312328428, 17354970081364360712, 12799889479207199051, 2183722008478336351,
  2252049032634660513, 1203951926889353816, 17189152832787161484, 1678311225368095883,
  16820830284098177968, 750878540242363834, 12036809553409445863, 1437925747857497493,
  18406903188315819403, 363903300516095040, 17504213517858530134, 5891238841320348629,
  1407836604986784320, 1378886592305993426, 6335650657515003508, 1787004072413414696,
  17335325476318639547, 13114857359375614667, 4773741998576303917, 13496089252698356636,
  17102365122859196996, 6719269497114401485, 6517149370512893800, 17450051659358640920,
  238350658843650750, 1206158613247081572, 17436634388045677198, 6404095094184540887,
  857725007453681315, 13404955231055411513, 121307111693450782, 13062119214443774880,
  678259668729965071, 12779740298933149130, 1659251456353353896, 5423937175661240062,
  628441722462999664, 12638128465046741865, 17811027600800898601, 6701835320176608433,
  6320884278235350725, 16312198225217026107, 12115895332559744008, 6463701626264873549,
  204904841156120784, 1964218082429205618, 12717323720867176641, 17760997665177439372,
  11922578655892048432, 14180440541463820703, 11577249862231658713, 10466527016542058750]

def towerInv : List ℕ := [1, 248875975102564017, 382324322621859832, 6791893132036511054,
  1244050817056104081, 2009279452037920054, 16467403437794354927, 16863717278343083295,
  1884606724266973011, 4747689563839681939, 6779877254022319942, 18430739447801469183,
  5559896871403124650, 1876684449317277312, 1865131737227706663, 4622712455089672642,
  6853390321891388835, 16467587857891282678, 12298351713788100587, 11952235662460354383,
  16438738542455876395, 17366736497102639992, 1426709612574252525, 5870432388164345882,
  18023495366902477331, 13719455089649220406, 6854511057570047320, 5882663196195447914,
  6538738369149365243, 1475139189689857980, 12368961031449833573, 5132329314790307319,
  16522617857553092962, 6209148076137348682, 5583636990866999549, 393976928123692403,
  12866619806130112659, 12567522200268062564, 16658241870352886799, 18254726667080083530,
  5606840858750154952, 12707425945439738974, 5169423455592589896, 12671390163840300943,
  2179839619145712883, 5842517645560139172, 12798783527349836283, 11667797599484584327,
  160133844876273526, 130134335927819832, 13387652426554036748, 12726609236479579262,
  16531555962664945043, 17246362569415324545, 12800363053599804885, 13503430827700097544,
  17582622199039950004, 17691373665956807080, 840396266931527713, 6554304749565783802,
  12961419634816474940, 7526136540215201102, 13761942787791398224, 3381721842324699001]

theorem tower_table : (List.range 64).map towerW = towerLit := by decide +kernel

theorem tower_cert : towerInv.map (comb towerLit) = (List.range 64).map (2 ^ ·) := by
  decide +kernel

theorem ev_towerW (j : ℕ) : ev xK (towerW j) =
    aK ^ (j % 8) * t1K ^ (j / 8 % 2) * t2K ^ (j / 16 % 2) * t3K ^ (j / 32 % 2) := by
  rw [towerW, ev_mulpow _ _ (by decide +kernel), ev_mulpow _ _ (by decide +kernel),
    ev_mulpow _ _ (by decide +kernel), ev_mulpow _ _ (by decide +kernel), ev_one, one_mul]
  rfl

theorem tower_linearIndependent :
    LinearIndependent (ZMod 2) (fun p : Fin 8 × Fin 2 × Fin 2 × Fin 2 =>
      aK ^ (p.1 : ℕ) * t1K ^ (p.2.1 : ℕ) * t2K ^ (p.2.2.1 : ℕ) * t3K ^ (p.2.2.2 : ℕ)) := by
  refine li_of_cert (by simp) _ towerLit towerInv ?_ tower_cert
  intro c hc
  rw [← tower_table] at hc
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
  exact ⟨(⟨j % 8, by omega⟩, ⟨j / 8 % 2, by omega⟩, ⟨j / 16 % 2, by omega⟩, ⟨j / 32 % 2, by omega⟩),
    ev_towerW j⟩

def cantorLit : List ℕ := [1, 1858076378458151938, 11637837820279650196, 6753221685647269128,
  13363258058013790410, 5916261553440163678, 233317187178767958, 13079698300183580688,
  4649888325312328428, 58779378574352764, 12670222724308607522, 16426228290995006200,
  6493543812307835064, 690313347383353928, 1048968237895185732, 11718668939902537562,
  16820830284098177968, 6001450622792949068, 12480139458255792798, 5372178130052966438,
  11811188456791687696, 6893087819548098256, 11784223750553547998, 16795880002821687768,
  17912355520934743958, 6218866736850678610, 12480526167760891192, 6314909037432299316,
  12751101101690848154, 16952366619910512524, 6117505913754744912, 13143866455446828242,
  17102365122859196996, 5925241350236191268, 12176818232611127494, 16502291637867083648,
  17542765725419283314, 17028347123751543320, 18000312964149577702, 16534445520868892204,
  17161557304395074674, 5324121532662756954, 13287475806413327296, 5707744224305166272,
  11747356961335945266, 6800161288944801510, 13696300369892101792, 18309965323404167314,
  16295832058467174260, 17622839248569883930, 17579226191179453168, 5078969875372617968,
  12712723051118284994, 6654375048001371158, 11551141183881334444, 4702604101662826176,
  12925850839536055858, 4852407998380280662, 12706867627912314012, 17468925919347029954,
  16859018510229988324, 16503444714441848694, 4966917950118720830, 11367992523182059956]

noncomputable def cantorK (i : ℕ) : K64 := ev xK (cantorLit.getD i 0)

theorem cantor_chain_words : ∀ i < 63, cantorLit.getD (i + 1) 0 < 2 ^ 64 ∧
    mulm fKn 64 (cantorLit.getD (i + 1) 0) (cantorLit.getD (i + 1) 0) ^^^ cantorLit.getD (i + 1) 0
      = cantorLit.getD i 0 := by decide +kernel

theorem cantor_chain : cantorK 0 = 1 ∧ (∀ i < 63, cantorK (i + 1) ^ 2 + cantorK (i + 1) = cantorK i) ∧
    t1K = cantorK 8 ∧ t2K = cantorK 16 ∧ t3K = cantorK 32 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : cantorLit.getD 0 0 = 1 := by decide +kernel
    rw [cantorK, this, ev_one]
  · intro i hi
    obtain ⟨h1, h2⟩ := cantor_chain_words i hi
    rw [cantorK, cantorK, ← h2, ev_xor, ev_mulm xK fKn 64 ev_xK _ _ h1, sq]
  · have : cantorLit.getD 8 0 = t1W := by decide +kernel
    rw [cantorK, this, t1K]
  · have : cantorLit.getD 16 0 = t2W := by decide +kernel
    rw [cantorK, this, t2K]
  · have : cantorLit.getD 32 0 = t3W := by decide +kernel
    rw [cantorK, this, t3K]

end Aggregate.Circuit
