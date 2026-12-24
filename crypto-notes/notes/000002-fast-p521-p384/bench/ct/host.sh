#!/bin/bash
# host.sh, as root on a machine of one's own (Linux, x86-64); the settings last until they are undone or the machine restarts.
#   host.sh quiet          fixed clock, interrupts and kernel work on CPUs 0 and 1, counters readable by user code
#   host.sh on|off NAME    on all cores: PSFD or DDPD_U (bits 7 and 8 of IA32_SPEC_CTRL), DOITM (bit 0 of IA32_UARCH_MISC_CTL); prints what the cores then hold
cpu=/sys/devices/system/cpu
case $1 in
quiet)
    for f in $cpu/cpu*/cpufreq/scaling_governor; do echo performance > $f; done
    for f in $cpu/intel_pstate/no_turbo /proc/sys/kernel/perf_event_paranoid; do echo 1 > $f; done
    for f in $cpu/cpufreq/boost /proc/sys/kernel/{nmi_watchdog,watchdog,numa_balancing}; do echo 0 > $f; done
    for f in /proc/irq/*/smp_affinity_list; do echo 0,1 > $f; done
    echo 3 > /sys/devices/virtual/workqueue/cpumask ;;
on | off)
    modprobe msr
    python3 - $1 $2 <<'E' ;;
import collections, glob, os, sys
msr, bit = {"PSFD": (0x48, 7), "DDPD_U": (0x48, 8), "DOITM": (0x1B01, 0)}[sys.argv[2]]
seen = collections.Counter()
for f in glob.glob("/dev/cpu/*/msr"):
    d = os.open(f, os.O_RDWR)
    v = int.from_bytes(os.pread(d, 8, msr), "little") & ~(1 << bit) | (sys.argv[1] == "on") << bit
    os.pwrite(d, v.to_bytes(8, "little"), msr)
    seen[os.pread(d, 8, msr)[::-1].hex()] += 1
print(hex(msr), dict(seen))
E
esac 2> /dev/null
