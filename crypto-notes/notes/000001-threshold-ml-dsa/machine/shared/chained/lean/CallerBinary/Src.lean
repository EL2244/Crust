import Small.TopDef
import CallerProg.Code
/-! The procedures of the program, by the keys of their names. -/
namespace Small
open Threshold Threshold.Processor
open Lang

def checksEntries : List Proc := CCode.entries.map CCode.entry
def srcChecks : Source where
  E := List.zip [
  109261424259944, 7160553457347817063, 27970959153652581, 27970984739629412, 27970997860003431, 7160563297268887143,
  120134115214578212201063781, 27970972172776052, 1833105334416169071476, 27970916304645477] checksEntries
  L := [
  (7160569911619904868, CCode.c_tested), (1667198053, CCode.c_le), (109261491893108, CCode.c_list), (109261391622765, CCode.c_form),
  (27970941790479730, CCode.c_later), (27970971971448933, CCode.c_shape), (7160568876465546596, CCode.c_stored),
  (27970954926059123, CCode.c_opens), (27970899075755620, CCode.c_bound), (426802439544, CCode.c_hex), (109261491891813, CCode.c_line),
  (27970911994208620, CCode.c_equal), (7160569924269208179, CCode.c_theirs), (109261543010931, CCode.c_ours),
  (426803098990, CCode.c_run), (109261508669029, CCode.c_mine), (426802832759, CCode.c_new), (27970894796255860, CCode.c_apart),
  (120134132942424238744298852, CCode.c_described), (426802177379, CCode.c_dec), (109261676835428, CCode.c_word),
  (109261525186676, CCode.c_next), (7160568876230669427, CCode.c_starts), (7160556717177333092, CCode.c_headed),
  (27970950379955556, CCode.c_named), (109261391228005, CCode.c_file), (109261625849972, CCode.c_text), (426802836845, CCode.c_num),
  (426802636153, CCode.c_key), (109261474855283, CCode.c_keys), (27970989152234597, CCode.c_whole),
  (7160568811839710580, CCode.c_secret), (109261608807781, CCode.c_same), (109261341290617, CCode.c_copy),
  (1833101119979476577895, CCode.c_closing), (545219998435105577201253, Kp.store_lane), (139557429845794664504189284, Kp.sponge_read),
  (2341385144927743778329071561570917, Kp.sponge_squeeze), (7738700813193404262, Kp.keccak_f),
  (545146210335135408615282, Kp.sponge_xor), (9146035722373999114242269082210, Kp.sponge_absorb), (7160568859285415781, CCode.c_sponge),
  (109261609263411, CCode.c_sha3)]
  H := [
]

end Small
